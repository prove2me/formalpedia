-- Prove2me | Theorems.hex_ee.hex_c3.Thm_GlobalTheory_OrthoFrame_GramSchmidt_dmin_frm_of_lt
-- name    : GlobalTheory.OrthoFrame.GramSchmidt.dmin_frm_of_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:48:45.618453+00:00
-- url     : https://prove2.me/theorems/eec3bb73-c87e-5ec3-a7ee-1474e7910318
-- title:
--   Gram Schmidt: dmin frm of lt
-- statement:
--   The Gram Schmidt construction uses the dmin frm of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrthogonalRationalFrameFlagDomain.lean#L29-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrthogonalRationalFrameFlagDomain.lean#L29-L44

import Mathlib
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_48.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImEmbHermSelf
import Definitions.hex_2f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthogonalRationalFrameFlagDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.OrthoFrame GlobalTheory.OrthoFrame.GramSchmidt
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.OrthoFrame.GramSchmidt.dmin_frm_of_lt (Ψ : Finset (E →+* ℂ)) (G : Matrix (Fin r) (Fin r) E)
    (u : Fin r → Fin r → E) (i : Fin (r + 1))
    (ho : ∀ j k : Fin r, (j : ℕ) < i → (k : ℕ) < i → j ≠ k → herm G (u j) (u k) = 0) (τ : Ψ) :
    dmin G (frm Ψ u) τ i = ∏ k : Fin i, τ.1 (herm G (u (Fin.castLE (Nat.le_of_lt_succ i.isLt) k))
      (u (Fin.castLE (Nat.le_of_lt_succ i.isLt) k))) := by sorry
