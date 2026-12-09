-- Prove2me | Theorems.hex_e8.hex_9f.Thm_GlobalTheory_FlagTan_exists_sub_mem_Fil
-- name    : GlobalTheory.FlagTan.exists_sub_mem_Fil
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:12:26.907105+00:00
-- url     : https://prove2.me/theorems/e89f9fb0-8415-562b-b016-0b0d98917080
-- title:
--   Flag Tan: exists sub mem Fil
-- statement:
--   The Flag Tan construction uses the exists sub mem Fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerMatrixUnique.lean#L162-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerMatrixUnique.lean#L162-L183

import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeOrdVpBaseChangeOfNeBot
import Definitions.hex_62.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeG
import Definitions.hex_92.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerMatrixUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt
open scoped Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FlagTan
open GlobalTheory.DeRham GlobalTheory.Cris GlobalTheory.Published ReciprocityTheory.ChartRestriction.G.PullbackSections MonoidalCategory CartesianMonoidalCategory MonObj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {K : Type} [Field K] [Algebra c.F K]
variable {y : FrPt Xo c K} {B : Over (Sp K)} [GrpObj B] [IsCommMonObj B] {ρ : B.left ⟶ Xo.univ.t.G.left}
  (hρ : IsGrpPullback B Xo.univ.t.G y.x ρ)
include hρ

theorem GlobalTheory.FlagTan.exists_sub_mem_Fil (hL : LieExact B) {vb : (Σ σ : E →+* ℂ, Fin (Dw.mult σ)) → (epsR K ⟶ B)}
    {kb : (Σ σ : E →+* ℂ, Fin (Dw.mult σ)) → HdR B} (hv : ∀ k, pushHom hρ (epsR K) (vb k) = tv (fullB y k))
    (hl : ∀ k, IsLieImage (kb k) (vb k)) (h : HdR B) : ∃ a : (Σ σ : E →+* ℂ, Fin (Dw.mult σ)) → K,
      h - ∑ k, a k • kb k ∈ Fil B := by sorry
