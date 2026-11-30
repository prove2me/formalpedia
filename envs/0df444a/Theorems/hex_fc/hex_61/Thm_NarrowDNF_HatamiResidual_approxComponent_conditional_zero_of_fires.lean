-- Prove2me | Theorems.hex_fc.hex_61.Thm_NarrowDNF_HatamiResidual_approxComponent_conditional_zero_of_fires
-- name    : NarrowDNF.HatamiResidual.approxComponent_conditional_zero_of_fires
-- status  : Proved
-- author  : @chenghua.liu
-- created : 2026-11-13T08:32:48.435226+00:00
-- url     : https://prove2.me/theorems/fc61162e-096c-41df-9cc7-0e7d54e04007
-- title:
--   Vanishing conditional component on a fired proper sub-support
-- statement:
--   Let $I$ be finite, $0<p<1$, $J$ a local activation family, and $f$ real valued. Suppose $T\subseteq S$ but $S\nsubseteq T$, and $J$ fires $T$ at an input $x_0$. Let $\widetilde F_S=E_p[F_S\mid\mathcal F_{J_S}]$. The coordinate-fiber average satisfies
--   $$E_p[\widetilde F_S\mid x|_T=x_0|_T]=0.$$
--   Here $J_S$ retains the original activations indexed inside $S$. The result is the fired-overlap cancellation used when estimating products of components on distinct supports.
-- source:
--   https://github.com/liuchliuch/narrow-dnf-lean/blob/eecadd6a5ea0a331d6cf9fd5cb39fc6ec854b372/NarrowDNF/HatamiResidual.lean#L579-L612

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_5c.Def_NarrowDNF_Adaptive
import Definitions.hex_43.hex_e6.Def_NarrowDNF_Certificates
import Definitions.hex_a9.hex_82.Def_NarrowDNF_ConditionalExpectation
import Definitions.hex_d7.hex_49.Def_NarrowDNF_CoordinateShift
import Definitions.hex_ed.hex_2f.Def_NarrowDNF_Fourier
import Definitions.hex_ca.hex_bf.Def_NarrowDNF_HatamiActivation
import Definitions.hex_15.hex_51.Def_NarrowDNF_HatamiResidual
import Definitions.hex_8a.hex_77.Def_NarrowDNF_Influence
import Definitions.hex_92.hex_a9.Def_NarrowDNF_LoadTransport
import Definitions.hex_c4.hex_f8.Def_NarrowDNF_ProductMeasure
import Theorems.hex_ea.hex_ba.Thm_NarrowDNF_ConditionalExpectation_adaptiveCode_eq_iff
import Theorems.hex_1e.hex_f2.Thm_NarrowDNF_ConditionalExpectation_residual_orthogonal
import Theorems.hex_17.hex_92.Thm_NarrowDNF_HatamiResidual_component_conditional_zero
import Theorems.hex_b4.hex_96.Thm_NarrowDNF_HatamiResidual_fired_fiber_indicator_measurable

namespace NarrowDNF
end NarrowDNF

namespace NarrowDNF.Activation
end NarrowDNF.Activation

namespace NarrowDNF.ConditionalExpectation
end NarrowDNF.ConditionalExpectation

namespace NarrowDNF.FiberShift
end NarrowDNF.FiberShift

namespace NarrowDNF.Fourier
end NarrowDNF.Fourier

namespace NarrowDNF.HatamiActivation
end NarrowDNF.HatamiActivation

namespace NarrowDNF.HatamiResidual
end NarrowDNF.HatamiResidual

namespace NarrowDNF.Influence
end NarrowDNF.Influence

namespace NarrowDNF.ProductMeasure
end NarrowDNF.ProductMeasure
noncomputable section
open scoped BigOperators
open NarrowDNF
open NarrowDNF.HatamiResidual
open ProductMeasure
attribute [local instance] Classical.propDecidable
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem NarrowDNF.HatamiResidual.approxComponent_conditional_zero_of_fires {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (J : Activation ι) (f : Cube ι → ℝ) (S T : Finset ι) (hTS : T ⊆ S)
    (hST : ¬ S ⊆ T) (x0 : Cube ι) (hfire : J.fires T x0) :
    ConditionalExpectation.mean (restriction T) (weight p) (approxComponent p J f S)
      (restriction T x0) = 0 := by sorry
