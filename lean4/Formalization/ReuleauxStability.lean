import Formalization.ReuleauxStability.Density
import Formalization.ReuleauxStability.Pair
import Formalization.ReuleauxStability.Midpoint
import Formalization.ReuleauxStability.Main
import Formalization.ReuleauxStability.Directions
import Formalization.ReuleauxStability.Tails
import Formalization.ReuleauxStability.MatchingStatement
import Formalization.ReuleauxStability.AngularTails
import Formalization.ReuleauxStability.LocalWeakStar
import Formalization.ReuleauxStability.ProfileSum
import Formalization.ReuleauxStability.TailLoss
import Formalization.ReuleauxStability.MatchedCriteria
import Formalization.ReuleauxStability.CurvatureData
import Formalization.ReuleauxStability.GreenRecovery
import Formalization.ReuleauxStability.SplitMoments
import Formalization.ReuleauxStability.Inradius
import Formalization.ReuleauxStability.InteriorContrast
import Formalization.ReuleauxStability.TwoNormals
import Formalization.ReuleauxStability.SymmetricStrips
import Formalization.ReuleauxStability.Examples

/-! Quantitative stability of the Reuleaux triangle among planar bodies of
constant width one. `Reuleaux.theorem_1_1` gives the two sharp expansions.
The angular formulation uses [0,π] with endpoints identified by the
shorter angular distance. `TwoNormals` treats the two interior insertions
in §3. `ProfileSum` and `TailLoss` give the limiting profile bounds and
the loss from a retained tail in §5. `Examples` includes the additional
strips and the heptagon in §6.
See `Audit/ReuleauxStability.lean` for the numbered results, supporting
statements and kernel dependencies. -/
