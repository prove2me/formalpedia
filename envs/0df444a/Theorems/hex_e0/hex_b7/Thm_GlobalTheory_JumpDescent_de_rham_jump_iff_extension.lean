-- Prove2me | Theorems.hex_e0.hex_b7.Thm_GlobalTheory_JumpDescent_de_rham_jump_iff_extension
-- name    : GlobalTheory.JumpDescent.de_rham_jump_iff_extension
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:04:34.503355+00:00
-- url     : https://prove2.me/theorems/e0b76cad-816f-4677-90bc-8501df5d7067
-- title:
--   Jump Descent: de rham jump iff extension
-- statement:
--   The Jump Descent construction uses the de rham jump iff extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DeRhamJumpDescent.lean#L211-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DeRhamJumpDescent.lean#L211-L231

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_b3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpDescent
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]

theorem GlobalTheory.JumpDescent.de_rham_jump_iff_extension {K K' : FinExt l} (h : K.1 ≤ K'.1) (ρ : Representation LL ↥(GK K) V)
    (u : ℤ) :
    (DdR (P.PD K') (ρ.comp (Subgroup.inclusion (GK_le h))) ⊓
        FilV (P.PD K') (LL := LL) (V := V) (u + 1) ≠
      DdR (P.PD K') (ρ.comp (Subgroup.inclusion (GK_le h))) ⊓
        FilV (P.PD K') (LL := LL) (V := V) u) ↔
    (DdR (P.PD K) ρ ⊓ FilV (P.PD K) (LL := LL) (V := V) (u + 1) ≠
      DdR (P.PD K) ρ ⊓ FilV (P.PD K) (LL := LL) (V := V) u) := by sorry
