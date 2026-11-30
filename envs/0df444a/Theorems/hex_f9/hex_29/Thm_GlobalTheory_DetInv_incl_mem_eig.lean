-- Prove2me | Theorems.hex_f9.hex_29.Thm_GlobalTheory_DetInv_incl_mem_eig
-- name    : GlobalTheory.DetInv.incl_mem_eig
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:42:08.034956+00:00
-- url     : https://prove2.me/theorems/f9292d88-3792-494e-a052-ca6370ff6524
-- title:
--   Det Inv: incl mem eig
-- statement:
--   The Det Inv construction uses the incl mem eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrDeterminantFrameRank.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrDeterminantFrameRank.lean#L20-L28

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicityStatement
import Definitions.hex_52.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantProductOrdersStatement
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMapsEigenspacesStatement
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarActionStatement
import Definitions.hex_c0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantFrameRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
variable {O : Type} [CommRing O] {C : Type} [Field C] [Algebra O C]

theorem GlobalTheory.DetInv.incl_mem_eig {Λ : Type} [CommRing Λ] {h : ℕ} (ρ : Λ → Matrix (Fin h) (Fin h) O)
    (σ : Λ →+* O) (l : Fin h → O) (hl : ∀ a, ρ a *ᵥ l = σ a • l) : incl C h l ∈ eig C ρ σ := by sorry
