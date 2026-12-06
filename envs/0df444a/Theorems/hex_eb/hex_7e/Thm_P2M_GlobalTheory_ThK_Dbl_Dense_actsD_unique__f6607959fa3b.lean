-- Prove2me | Theorems.hex_eb.hex_7e.Thm_P2M_GlobalTheory_ThK_Dbl_Dense_actsD_unique__f6607959fa3b
-- name    : P2M_GlobalTheory_ThK_Dbl_Dense_actsD_unique__f6607959fa3b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:29:17.87064+00:00
-- url     : https://prove2.me/theorems/eb7ee3dd-062a-571b-833e-84b488fd25b4
-- title:
--   P2 M Global Theory Th K Dbl Dense acts D unique  f6607959fa3b: P2 M Global Theory Th K Dbl Dense acts D unique  f6607959fa3b
-- statement:
--   The P2 M Global Theory Th K Dbl Dense acts D unique  f6607959fa3b construction uses the P2 M Global Theory Th K Dbl Dense acts D unique  f6607959fa3b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RealInvL.lean#L263-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RealInvL.lean#L263-L272

import Mathlib
import Definitions.hex_ec.hex_00.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsRealStructure
import Definitions.hex_7b.hex_ac.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_SchwartzDqTendsto
import Definitions.hex_c0.hex_36.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RealInvL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Dense
open scoped TensorProduct NNReal ENNReal Matrix SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {κ : Type} [Fintype κ]
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
open scoped Classical

theorem P2M_GlobalTheory_ThK_Dbl_Dense_actsD_unique__f6607959fa3b (M : Model σ X W) {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ)
    {u : Matrix (Fin n) (Fin d) (AE F E)} (hu : At (evI F) u) {f f₁ : SInf F (Fin n × Fin d)}
    (h : ActsD (evI F) (M.heisLine ψ u) f f₁) : f₁ = dop (aOf M u) (lOf M u) f := by sorry

alias «GlobalTheory».«ThK».«Dbl».«Dense».«actsD_unique'» := P2M_GlobalTheory_ThK_Dbl_Dense_actsD_unique__f6607959fa3b
