-- Prove2me | Theorems.hex_f0.hex_57.Thm_MetricSelfDualCompletion_Completion_Host_AG_ag_dx0_local_bound
-- name    : MetricSelfDualCompletion.Completion.Host.AG.ag_dx0_local_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:41:51.899598+00:00
-- url     : https://prove2.me/theorems/f0575110-dc15-5e39-a015-152cc035aa34
-- title:
--   Local orders of $dx_0$ on the Garcia–Stichtenoth level $E_h$
-- statement:
--   Let $E_h$ be level $h$ of the second Garcia–Stichtenoth tower over $\mathbb F_{256}$ ($q=16$), with bottom coordinate $x_0$, and put $w = x_0^{16}+x_0$. Let $Q$ be any place of $E_h$, with normalized valuation $v_Q$. Then at least one of the following holds.
--
--   1. $v_Q(x_0)\ge 0$ and $$v_Q(dx_0)\le 2\,v_Q(w).$$
--   2. $v_Q(x_0)\le 0$ and $$v_Q(w)=16\,v_Q(x_0), \qquad v_Q(dx_0)=-2.$$
--
--   Here $dx_0$ is the canonical generator of the differentials of $E_h/\mathbb F_{256}$. The second alternative describes the poles of $x_0$. Combined with $\deg\operatorname{div}(dx_0)=2g-2$, this local description gives $\operatorname{div}(dx_0)\le 2\operatorname{div}(w)+32(x_0)_\infty - 2Q_\infty$ for any pole $Q_\infty$ of $x_0$, and hence the genus bound $g(E_h)\le 16\cdot16^h$.
-- source:
--   Garcia–Stichtenoth 1996, On the asymptotic behaviour of some towers of function fields over finite fields, J. Number Theory 61, Lemmas 2.3–2.4 (ramification only above x_0 in F_16 ∪ {∞}) and Dedekind's different theorem (Stichtenoth Thm 3.5.1, Remark 4.3.7 for v(dx))

import Mathlib
import Definitions.hex_6f.hex_81.Def_MetricSelfDualCompletion_Completion_Host_AGModel
import Definitions.hex_9e.hex_db.Def_QEC_Coding_AlgebraicGeometry_Differentials_CanonicalDifferential
import Theorems.hex_c0.hex_3c.Thm_QEC_Coding_AlgebraicGeometry_FunctionFieldDifferential_functionFieldDifferentialGenerator_ne_zero
import Definitions.hex_6f.hex_aa.Def_QEC_Coding_AlgebraicGeometry_Towers_GaloisBase

namespace MetricSelfDualCompletion.Completion.Host.AG

open QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
open QEC.Coding.AlgebraicGeometry.FunctionFieldDifferential

theorem ag_dx0_local_bound (h : ℕ) (Q : GlobalPlace F256 (SourceField h)) :
    (0 ≤ Q.order (algebraMap (RatFunc F256) (SourceField h) RatFunc.X) ∧
      differentialOrder Q (functionFieldDifferentialGenerator (k := F256) (F := SourceField h))
        functionFieldDifferentialGenerator_ne_zero ≤
        2 * Q.order (algebraMap (RatFunc F256) (SourceField h) galoisBaseW)) ∨
    (Q.order (algebraMap (RatFunc F256) (SourceField h) RatFunc.X) ≤ 0 ∧
      Q.order (algebraMap (RatFunc F256) (SourceField h) galoisBaseW) =
        16 * Q.order (algebraMap (RatFunc F256) (SourceField h) RatFunc.X) ∧
      differentialOrder Q (functionFieldDifferentialGenerator (k := F256) (F := SourceField h))
        functionFieldDifferentialGenerator_ne_zero = -2) := by sorry

end MetricSelfDualCompletion.Completion.Host.AG
