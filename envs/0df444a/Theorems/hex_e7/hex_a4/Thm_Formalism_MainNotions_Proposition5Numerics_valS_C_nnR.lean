-- Prove2me | Theorems.hex_e7.hex_a4.Thm_Formalism_MainNotions_Proposition5Numerics_valS_C_nnR
-- name    : Formalism.MainNotions.Proposition5Numerics.valS_C_nnR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:06:34.399574+00:00
-- url     : https://prove2.me/theorems/e7a4124c-daec-51db-b1d2-50c0d3642f2b
-- title:
--   Proposition5 Numerics: val S C nn R
-- statement:
--   The Proposition5 Numerics construction uses the val S C nn R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LowestWeightCNonpos.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LowestWeightCNonpos.lean#L33-L38

import Definitions.hex_2b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDefs
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_44.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LowestWeightCNonpos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {R : Type} [CommRing R] {ι : Type} {n : ℕ} [NeZero n]

theorem Formalism.MainNotions.Proposition5Numerics.valS_C_nnR (LL : Letters ι) (S : Set ι) (c : R) :
    0 ≤ valS LL S (C c : MvPolynomial (ι × Fin n) R) := by sorry
