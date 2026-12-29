"""Render the vector figures from the formulas and the fit in the paper."""
import os
from pathlib import Path

HERE = Path(__file__).resolve().parent
os.environ.setdefault("MPLCONFIGDIR", str(HERE/".mplconfig"))
os.environ["SOURCE_DATE_EPOCH"] = "1798329600"
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
import numpy as np
from geometry import L, S, a, b, Body, triangle, pentagon, insertions, split as with_extra
from check import error, rigid

OUT = HERE.parent/"07_final"/"figures"
OUT.mkdir(exist_ok=True, parents=True)
ink, teal, red, rule = "#163957", "#006D69", "#AF4828", "#C9D5DB"
plt.rcParams.update({"font.family":"DejaVu Sans", "mathtext.fontset":"stix",
                     "font.size":9, "axes.edgecolor":rule, "text.color":ink,
                     "xtick.color":ink, "ytick.color":ink, "pdf.fonttype":42,
                     "axes.spines.right":False, "axes.spines.top":False})


def tent():
    fig, (left,right) = plt.subplots(1, 2, figsize=(7.1, 2.26), gridspec_kw={"width_ratios":[1,1.25]})
    fig.subplots_adjust(left=.052, right=.975, bottom=.17, top=.83, wspace=.23)
    x = np.linspace(0,L,601)
    s = L/3
    A = a(x)+b(x)
    data = np.sin(np.minimum(x,s))*np.sin(L-np.maximum(x,s))/(S*S*(a(s)+b(s)-1))
    left.set_title("A    Single-sector fit",loc="left",fontsize=10,weight="bold",color=ink)
    left.plot(x,data,c=ink,lw=1.8)
    left.plot(x,A,c=red,ls="--",lw=1.45)
    left.fill_between(x,data,A,color=teal,alpha=.09)
    for j in [0,200,600]:
        left.plot([x[j]]*2,[A[j],data[j]],color=teal,lw=1.55,marker="o",ms=3,clip_on=False)
    left.text(.53,1.93,"kernel",color=ink)
    left.text(.10,1.28,"fit",color=red)
    left.set(xlim=(0,L),ylim=(-.05,2.35))
    left.set_xticks([0,s,L],["0","$s$","$L$"])
    left.set_yticks([0,1,2])
    right.set_title("B    Residual after fitting",loc="left",fontsize=10,weight="bold",color=ink)
    for y in [-1,0,1]:
        right.axhline(y,color=rule,ls="--" if y else "-",lw=.9)
    right.axvspan(0,L,color=teal,alpha=.075)
    for z,y in [(x-L,b(x)), (x,data-A), (x+L,a(x))]:
        right.plot(z,y,color=teal,lw=1.85)
        right.scatter(z[[0,-1]],y[[0,-1]],s=12,c=teal,zorder=5,clip_on=False)
    right.scatter([s],[1],s=16,c=red,zorder=5)
    right.set(xlim=(-L,2*L),ylim=(-1.2,1.2))
    right.set_xticks([-L,0,s,L,2*L],["$-L$","0","$s$","$L$","$2L$"])
    right.set_yticks([-1,0,1])
    fig.savefig(OUT/"tent.pdf")
    plt.close(fig)


def split():
    fig, axes = plt.subplots(1,3,figsize=(7.1,2.32),gridspec_kw={"width_ratios":[1,1,1.55]})
    fig.subplots_adjust(left=.015,right=.975,top=.83,bottom=.06,wspace=.11)
    for ax,s in zip(axes[:2],[.36,.17]):
        body = Body(pentagon(s))
        ax.set_title(rf"$s={s:.2f}$",fontsize=11)
        ax.axis("off")
        ax.set_aspect("equal")
        ax.fill(*body.trace().T,facecolor="#E4F2F0",edgecolor=teal,linewidth=1.7)
        ax.plot(*triangle.trace().T,c=ink,lw=1.06,dashes=(3,2))
        ax.scatter(*body.vertices.T,s=18,zorder=5,edgecolors="white",lw=.55,c=red)
        ax.set(xlim=(-.59,.59),ylim=(-.51,.65))
    ax=axes[2]
    ax.set_title("Defect strips on a half turn",fontsize=9,weight="bold",color=ink)
    ax.set(xlim=(-1.62,1.62),ylim=(-.05,2.8))
    ax.axis("off")
    for s, y in [(.36,2),(.17,.81)]:
        q=pentagon(s)
        ax.text(-1.49,y+.3,rf"$s={s:.2f}$",fontsize=9)
        ax.add_patch(Rectangle((-1.5,y-.104),3,.208,color="#E4EBEE"))
        for j,row in enumerate(q):
            for l,r in row:
                p=(j+(l+r)/(2*L)+1.5)%3-1.5
                ax.add_patch(Rectangle((p-(r-l)/(2*L),y-.104),(r-l)/L,.208,
                                       fc=red if j==1 else teal))
        for z in [-1,0,1]:
            ax.plot([z,z],[y-.19,y+.19],lw=.95,color=ink)
    for z,txt in [(-1,"$-L$"),(0,"$0$"),(1,"$L$")]:
        ax.text(z,.46,txt,ha="center",va="top",fontsize=10)
    ax.text(.0,1.63,"$2s$",color=teal,ha="center",va="top",fontsize=10)
    ax.annotate("$b_s$",xy=(1.04,2.13),xytext=(1.32,2.45),ha="center",color=red,
                arrowprops=dict(arrowstyle="-",lw=.8,color=red))
    fig.savefig(OUT/"pentagon.pdf")
    plt.close(fig)


def diagnostics():
    fig,(ax,bx) = plt.subplots(1,2,figsize=(7.1,2.52),gridspec_kw={"width_ratios":[1.17,1]})
    fig.subplots_adjust(left=.056,right=.963,top=.83,bottom=.19,wspace=.32)
    body = Body(insertions([(0,L/3,.012)]))
    d,raw,phi,p,gap = rigid(body)
    t = np.linspace(0,3*L,2401)
    ax.set_title("A    Rigid fit of a pentagon",loc="left",fontsize=10,weight="bold",color=ink)
    for y in [-1,0,1]:
        ax.axhline(y,color=rule,ls="--" if y else "-",lw=.9)
    ax.axhspan(-1,1,color=teal,alpha=.05)
    ax.plot(t,error(body,t,0,np.zeros(2))/d,c=red,lw=1.55,dashes=(3,2))
    ax.plot(t,error(body,t,phi,p)/d,c=teal,lw=1.65)
    ax.text(.72,1.72,"matched at switches",fontsize=8.3,color=red)
    ax.text(1.21,.46,"after rigid fit",fontsize=8.3,color=teal)
    ax.set(xlim=(0,3*L),ylim=(-1.16,2.28))
    ax.set_xticks([0,L/3,L,2*L,3*L],["0","$L/3$","$L$","$2L$",r"$\pi$"])
    ax.set_yticks([-1,0,1,2])
    bx.set_title("B    Second coefficient",loc="left",fontsize=10,weight="bold",color=ink)
    bx.axhline(0,color=rule,lw=.95)
    for extra,color,shape in [(0,teal,"o"),(1,red,"s")]:
        target = 2**1.5*((2-np.sqrt(3))/3-extra*(1/S-1))
        xs = [.0025,.005,.01,.02,.04]
        scores = []
        for s in xs:
            K = Body(with_extra(s,extra*s**3))
            dist = rigid(K)[0]
            scores.append((dist/S-K.area()+triangle.area())/dist**1.5)
        bx.axhline(target,lw=.85,ls=(0,(3,2)),c=color)
        bx.plot(xs,scores,lw=1.22,c=color,marker=shape,ms=3.5)
        bx.scatter([0],[target],c="white",s=25,marker=shape,edgecolor=color,
                   zorder=4,clip_on=False)
    bx.text(.007,.12,"two short arcs",color=teal,fontsize=8.3)
    bx.text(.002,-.067,"with satellite",color=red,fontsize=8.3)
    bx.set(xlim=(0,.042),ylim=(-.24,.38))
    bx.set_xticks([0,.01,.02,.03,.04],["0",".01",".02",".03",".04"])
    bx.set_yticks([-.2,0,.2])
    bx.text(.0435,-.275,"$s$",fontsize=10,va="top",ha="left")
    fig.savefig(OUT/"diagnostics.pdf")
    plt.close(fig)


if __name__ == "__main__":
    tent()
    split()
    diagnostics()
