-- Prove2me | Theorems.hex_f7.hex_88.Thm_Formalism_L2_Pj_i2iAt_of
-- name    : Formalism.L2.Pj.i2iAt_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:15:07.148061+00:00
-- url     : https://prove2.me/theorems/f78890ca-e0af-5c20-a842-85194a8c7d13
-- title:
--   Pj: i2i At of
-- statement:
--   The Pj construction uses the i2i At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/IsBlockProd.lean#L98-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/IsBlockProd.lean#L98-L225

import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_bf.hex_bc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaValC
import Definitions.hex_67.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtPf
import Definitions.hex_bd.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtDataPf
import Definitions.hex_a0.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ContDiffAtOfDiff
import Definitions.hex_f1.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsBlockProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
  ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections
variable {D : D7} (T : Top D) (j : ℕ)

theorem Formalism.L2.Pj.i2iAt_of (hL : LawsP T) (hj : InR D j) (nab : NabV (T.Q.Xo j) T.Q.c)
    (hnab : ∃ _ : StarRing (𝓞 D.host.E), IsNab (T.Q.Xo j) T.Q.c nab)
    (w : WeightFamilies.Wt D j) (P₁ : MvPolynomial (LtN (T.Q.Dw j) w.n) T.Q.c.F) (hP : P₁ ∈ harmA T.Q.c (wtA w) w.n)
    (hP₁ : IsBlockProd P₁)
    (xR : ℝ) {N : ℕ} (wR : Fin (N + 1) → Rul (T.Q.Xo j) T.Q.c) (uL : WtR D.host.E) (th tableLineDegreeFive DF cc : ℝ)
    (hw : ∀ i, wR i ∈ cusp (T.Q.Xo j) T.Q.c (T.U j) uL.1 uL.2)
    (hTV : ThetaValCSt) (hGC : GenContain T j nab xR wR uL P₁) (hFT : FrameTie T j xR wR uL th P₁)
    (hRP : RunPar T j th tableLineDegreeFive DF cc P₁) :
    I2AtFramePoints (T.U j) xR wR uL th tableLineDegreeFive DF cc := by sorry
