"""Floating-point tests, independent of the analytic lower bound. No network."""
import math
import numpy as np
from scipy.optimize import linprog, minimize_scalar
from scipy.integrate import quad
from geometry import L, S, k, a, b, Body, unit, tangent, triangle, pentagon, insertions, split


def breaks(K, phi):
    return np.unique(np.r_[0., 2*np.pi, K.breaks, (triangle.breaks+phi) % (2*np.pi)])


def extrema(K, phi, shift):
    """Candidate angles for the exact maximum for fixed translation and angle."""
    theta = breaks(K, phi)
    mids = (theta[:-1]+theta[1:])/2
    j = np.searchsorted(K.ends, mids).clip(0, len(K.ends)-1)
    i = np.searchsorted(triangle.ends, (mids-phi) % (2*np.pi)).clip(0,len(triangle.ends)-1)
    co, si = unit(phi)
    C = K.centers[j]-triangle.centers[i] @ np.array([[co,si],[-si,co]])-shift
    stationary = np.arctan2(C[:,1], C[:,0]) % np.pi
    roots = np.r_[stationary, stationary+np.pi]
    lo, hi = np.tile(theta[:-1],2), np.tile(theta[1:],2)
    return np.r_[theta, roots[(lo < roots) & (roots < hi)]]


def error(K, theta, phi, shift):
    return K.support(theta)-triangle.support(theta-phi)-unit(theta)@shift


def fit_angle(K, phi, scale):
    """Solve the finite LP, then add violations at analytic extrema."""
    theta = np.r_[breaks(K, phi), np.linspace(0,np.pi,19)]
    for it in range(28):
        e = error(K, theta, phi, np.zeros(2))/scale
        U = unit(theta)
        A = np.column_stack((np.vstack((U,-U)), -np.ones(2*len(theta))))
        result = linprog([0,0,1], A_ub=A, b_ub=np.r_[e,-e],
                         bounds=[(None,None),(None,None),(0,None)], method="highs",
                         options={"primal_feasibility_tolerance":1e-9,
                                  "dual_feasibility_tolerance":1e-9})
        if not result.success:
            raise ArithmeticError(result.message)
        p = result.x[:2]*scale
        cand = extrema(K, phi, p)
        obs = np.abs(error(K,cand,phi,p))
        bound = result.fun*scale
        tol = 4e-9*scale+3e-15
        if abs(max(obs)-bound) <= tol:
            return max(obs), p
        theta = np.unique(np.r_[theta,cand[obs>bound+tol*.25]])
    raise ArithmeticError("translation exchange did not converge")


def angular_gap(K, phi, p, best, span, raw):
    """Cross-check the full rotation window by Taylor lower bounds (floating point)."""
    theta = np.unique(np.r_[extrema(K,phi,p),np.linspace(0,np.pi,37)])
    low = best
    stack = [(0.,span)]
    while stack:
        center, radius = stack.pop()
        U = unit(theta)
        angle = theta-center
        i = np.searchsorted(triangle.ends,angle%(2*np.pi)).clip(0,len(triangle.ends)-1)
        deriv = np.sum(triangle.centers[i]*tangent(angle),axis=-1)
        data = (K.support(theta)-triangle.support(angle))/raw
        basis = np.column_stack((U,-deriv))
        A = np.column_stack((np.vstack((basis,-basis)),-np.ones(2*len(theta))))
        result = linprog([0,0,0,1], A_ub=A, b_ub=np.r_[data,-data], method="highs",
                         bounds=[(None,None),(None,None),(-radius/raw,radius/raw),(0,None)],
                         options={"primal_feasibility_tolerance":1e-9,
                                  "dual_feasibility_tolerance":1e-9})
        if not result.success:
            raise ArithmeticError(result.message)
        # |H''| <= 1/sqrt(3), and restricting the set of normals lowers the infimum.
        lb = result.fun*raw-k*radius**2/2
        if best-lb > .0002*best**1.5+2e-8*raw+6e-15:
            # A direction inactive at the incumbent may be decisive for this interval.
            candidate = center+result.x[2]*raw
            trans = result.x[:2]*raw
            cand = extrema(K,candidate,trans)
            obs = np.abs(error(K,cand,candidate,trans))
            theta = np.unique(np.r_[theta,cand[obs>=max(obs)-1.e-9*raw]])
            if radius < 1e-10:
                raise ArithmeticError(f"unresolved rotation interval at {center}: gap {best-lb}")
            for sign in [-1,1]:
                stack.append((center+sign*radius/2,radius/2))
        else:
            low = min(low,lb)
    return best-low


def rigid(K):
    """Angular search with a separate window-wide lower check; no exact certificate."""
    zero = np.zeros(2)
    raw = max(abs(error(K,extrema(K,0,zero),0,zero)))
    # Any improving fit has ||H-RH|| <= 2*raw, by averaging over 120° turns.
    # Testing symmetric positions about one switch gives the window below.
    span = L-2*math.acos(min(1., S+math.sqrt(3)*raw))
    def objective(phi):
        return fit_angle(K,phi,raw)[0]
    grid = np.linspace(-span,span,13)
    vals = np.array([objective(phi) for phi in grid])
    trials = list(zip(vals,grid))
    for j in range(1,len(grid)-1):
        if vals[j] <= min(vals[j-1],vals[j+1]):
            r = minimize_scalar(objective,bounds=(grid[j-1],grid[j+1]),
                                method="bounded",options={"xatol":raw*2e-8})
            if not r.success:
                raise ArithmeticError(r.message)
            trials.append((r.fun,r.x))
    best, phi = min(trials)
    _, p = fit_angle(K,phi,raw)
    return best, raw, phi, p, angular_gap(K,phi,p,best,span,raw)


def green_area(q):
    """Quadrature using the Dirichlet formulas, not the reconstructed vertices."""
    M = Q = 0.
    for row in q:
        for lo,hi in row:
            M += quad(lambda s:a(s)+b(s)-1,lo,hi,epsabs=1e-15)[0]
            def v(t):
                val = 0.
                for x,y in row:
                    if t>x:
                        val += a(t)*(math.cos(x)-math.cos(min(y,t)))
                    if t<y:
                        val += b(t)*(math.cos(L-y)-math.cos(L-max(x,t)))
                return val
            Q += quad(v,lo,hi,epsabs=1e-15)[0]
    return M,Q


def examine(name, q, count):
    K = Body(q)
    assert len(K.vertices)==count
    t = np.linspace(0,np.pi,1601)
    assert np.max(abs(K.support(t)+K.support(t+np.pi)-1)) < 2e-12
    assert np.max(abs(K.support(np.arange(6)*L)-.5)) < 2e-12
    da = K.area()-triangle.area()
    M,Q = green_area(q)
    assert max(abs(da-M+Q), abs(K.segment_area()-K.area())) < 3e-12
    d, raw, phi, p, gap = rigid(K)
    beta = (d/S-da)/d**1.5
    print(f"{name:15s} {count:2d} {da:.10g} {d:.10g} {da/d:.8f} {beta: .8f}"
          f" {raw/d:.5f} {phi:.6g} {p[0]:.6g} {p[1]:.6g} {gap:.3g}")
    assert 0 < da <= 3*d+1e-10
    return da, d, beta


def layer_test():
    """Stress asymmetric profiles, including disconnected and thin outer pieces."""
    rng = np.random.default_rng(716221)
    scores = []
    for _ in range(1800):
        m = rng.uniform(.03,2.)
        P = val = 0.
        widths = []
        for _side in range(2):
            lens = rng.dirichlet(np.ones(7))*m
            gaps = rng.exponential(rng.uniform(.0001,2.),len(lens))
            x = t = 0.
            for g,d in zip(gaps,lens):
                x += g
                P += x*d+d*d/2
                val += 2*((m-t)*x*d+(m-t-x)*d*d/2-d**3/3)
                val += ((x+d)**3-x**3)/6
                x += d
                t += d
            widths.append(x)
        X,Y = widths
        val -= P*((X+Y)/6+math.sqrt(X*X+X*Y+Y*Y)/3)
        scores.append(val/P**1.5)
    assert max(scores) < (2-math.sqrt(3))/3
    print("Random layer pairs:",len(scores),"largest normalized score:",max(scores))


if __name__=="__main__":
    assert abs(triangle.area()-(np.pi-np.sqrt(3))/2)<1e-14
    print("case            n   excess     rigid_d    excess/d   beta_eff   raw/d   angle   tx  ty  gap")
    target = 2**1.5*(2-math.sqrt(3))/3
    print("beta target:",target)
    for s in [.16,.08,.04,.02,.01,.005,.0025]:
        da,d,coef = examine(f"split {s}",pentagon(s),5)
        assert abs(da-(k*s*s-s**3)) < 2*s**4
        assert abs(d-(s*s/2-(1+k)*s**3/2)) < 2*s**4
    assert abs(coef-target)<.012
    for s in [.04,.02,.01,.005,.0025]:
        da,d,sat = examine(f"extra {s}",split(s,s**3),7)
        assert abs(d-(s*s/2-(1+k)*s**3/2)) < 2*s**4
    drop = 2**1.5*(1/S-1)
    print("Satellite target:",target-drop)
    assert abs(sat-(target-drop))<.012
    for s in [.012,.001]:
        da,d,_ = examine(f"interior {s}",insertions([(0,L/3,s)]),5)
        assert abs(da/d-1/S)<3*s
        da,d,_ = examine(f"two {s}",insertions([(0,.32*L,s),(1,.64*L,s*.8)]),7)
        assert da/d > 1/S+.1
        da,d,_ = examine(f"three {s}",[[(L/2-s/2,L/2+s/2)]]*3,9)
        assert abs(da/d-3/(1+S))<4*s
        da,d,_ = examine(f"ends {s}",[[(0,s),(L-s,L)]]*3,9)
        assert abs(da/d-3)<6*s
    layer_test()
