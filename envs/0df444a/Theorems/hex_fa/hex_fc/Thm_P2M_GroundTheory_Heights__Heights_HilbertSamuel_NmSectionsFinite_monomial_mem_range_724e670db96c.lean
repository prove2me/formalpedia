-- Prove2me | Theorems.hex_fa.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_monomial_mem_range_724e670db96c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_monomial_mem_range_724e670db96c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:25:19.902137+00:00
-- url     : https://prove2.me/theorems/fafc17e0-3316-55df-95de-8bcebc2cb46d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite monomial mem range 724e670db96c: P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite monomial mem range 724e670d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite monomial mem range 724e670db96c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite monomial mem range 724e670db96c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsFinite.lean#L91-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsFinite.lean#L91-L100

import Mathlib
import Definitions.hex_3c.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsFinite
import Definitions.hex_27.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralClosureFinite
import Definitions.hex_f4.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsFinite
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.NmSectionsFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ κ, Fintype (ι κ)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_monomial_mem_range_724e670db96c (y : (Σ κ, ι κ) → Ω) {d : K → ℕ} {v : Ω} (hv : v ∈ secM y d) :
    monomial (expo d) v ∈ (mConeMap y).range := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NmSectionsFinite».«monomial_mem_range» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_monomial_mem_range_724e670db96c
