-- Prove2me | Theorems.hex_eb.hex_19.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_rowA_add
-- name    : Formalism.MainNotions.flipOneThree.Pf.qc_rowA_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:58:50.796003+00:00
-- url     : https://prove2.me/theorems/eb19c7b9-f2cf-5d87-9d68-32f4d2ef30df
-- title:
--   Pf: qc row A add
-- statement:
--   The Pf construction uses the qc row A add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/InitialMinorLiftFirstEntry.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/InitialMinorLiftFirstEntry.lean#L14-L21

import Definitions.hex_02.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DerivativeRepresentation
import Definitions.hex_08.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_InitialMinorLiftFirstEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.qc_rowA_add {K : Type} [CommRing K] {k n : ℕ} (a : Fin k) (f g : MvPolynomial (Fin k × Fin n) K) (d : ℕ)
    (hf : RowA a f d) (hg : RowA a g d) : RowA a (f + g) d := by sorry
