-- Prove2me | Theorems.hex_eb.hex_80.Thm_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_decomp_coord
-- name    : Formalism.MainNotions.N.Ln34.UniversalLiftFrames.decomp_coord
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:21:52.506167+00:00
-- url     : https://prove2.me/theorems/eb806746-e7ba-434c-b3ef-7117b55d2429
-- title:
--   Universal Lift Frames: decomp coord
-- statement:
--   The Universal Lift Frames construction uses the decomp coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DecompCoord.lean#L9-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DecompCoord.lean#L9-L67

import Definitions.hex_e1.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SatDVR
import Definitions.hex_43.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DecompCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalLiftFrames
open Module

theorem Formalism.MainNotions.N.Ln34.UniversalLiftFrames.decomp_coord {O LL : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field LL]
    [Algebra O LL] [IsFractionRing O LL] {L : Type*} [AddCommGroup L] [Module O L] {r m : ℕ}
    (bL : Basis (Fin r) O L) {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (C : ι₁ → Submodule LL (Fin r → LL)) (hC : ∀ τ, r ≤ finrank LL (C τ) + m)
    (Fs : ι₂ → Submodule LL (Fin r → LL)) (hF : ∀ τ, finrank LL (Fs τ) ≤ m) :
    ∃ (k : ℕ) (ell : Fin k → L) (Lr : Submodule O L) (P : Fin k → Fin r → O),
      finrank O Lr ≤ (Fintype.card ι₁ + Fintype.card ι₂) * m ∧
      (∀ j τ, (fun i => algebraMap O LL (bL.repr (ell j) i)) ∈ C τ) ∧
      (∀ i, bL i - ∑ j, P j i • ell j ∈ Lr) ∧
      (∀ τ, ∀ d ∈ Fs τ, ∀ j, ∑ i, algebraMap O LL (P j i) * d i = 0) := by sorry
