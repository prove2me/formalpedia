-- Prove2me | Theorems.hex_db.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseArith_aeval_sq_c7f338a28cb8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseArith_aeval_sq_c7f338a28cb8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:31:23.893612+00:00
-- url     : https://prove2.me/theorems/dbc90c2d-93ed-4ac3-8739-62edb17d2f41
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Arith aeval sq c7f338a28cb8: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Arith aeval sq c7f338a28cb8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Arith aeval sq c7f338a28cb8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Arith aeval sq c7f338a28cb8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseArith.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseArith.lean#L27-L35

import Mathlib
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_9d.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseArith
open Veronese

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseArith_aeval_sq_c7f338a28cb8 (D : ℕ) (f : MvPolynomial (Fin (D + 1)) ℤ) :
    aeval (x D ∘ sq D) f = algebraMap (MvPolynomial (Fin (D + 1)) ℚ) (Fld D)
      (MvPolynomial.map (Int.castRingHom ℚ) (expand 2 f)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseArith».«aeval_sq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseArith_aeval_sq_c7f338a28cb8
