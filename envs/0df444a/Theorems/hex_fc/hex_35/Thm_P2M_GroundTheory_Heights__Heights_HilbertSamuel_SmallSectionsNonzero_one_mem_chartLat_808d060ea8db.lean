-- Prove2me | Theorems.hex_fc.hex_35.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_one_mem_chartLat_808d060ea8db
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_one_mem_chartLat_808d060ea8db
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:26:19.963262+00:00
-- url     : https://prove2.me/theorems/fc35b866-1f77-53bf-aa4a-26b7fb1dba5c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero one mem chart Lat 808d060ea8db: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero one mem chart Lat 80
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero one mem chart Lat 808d060ea8db construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero one mem chart Lat 808d060ea8db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsNonzero.lean#L169-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsNonzero.lean#L169-L172

import Mathlib
import Definitions.hex_93.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionsNonzero
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionsNonzero
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_one_mem_chartLat_808d060ea8db (y : (Σ k, ι k) → Ω) (a : K → ℤ) : (1 : Ω) ∈ chartLat y a 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallSectionsNonzero».«one_mem_chartLat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_one_mem_chartLat_808d060ea8db
