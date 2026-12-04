-- Prove2me | Theorems.hex_f9.hex_27.Thm_P2M_GroundTheory_Global_Gamma__conj_aab3cd27da81
-- name    : P2M_GroundTheory_Global_Gamma__conj_aab3cd27da81
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:52:30.914494+00:00
-- url     : https://prove2.me/theorems/f927ab27-75ad-5222-a8bc-08508a2731ce
-- title:
--   P2 M Ground Theory Global Gamma  conj aab3cd27da81: P2 M Ground Theory Global Gamma  conj aab3cd27da81
-- statement:
--   The P2 M Ground Theory Global Gamma  conj aab3cd27da81 construction uses the P2 M Ground Theory Global Gamma  conj aab3cd27da81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremConj.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremConj.lean#L23-L26

import Mathlib
import Definitions.hex_a1.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremScaling
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_10.hex_11.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing ComplexConjugate Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem P2M_GroundTheory_Global_Gamma__conj_aab3cd27da81 (s : ℂ) : Gammaℂ (conj s) = conj (Gammaℂ s) := by sorry

alias «GroundTheory».«Global».«Gammaℂ_conj» := P2M_GroundTheory_Global_Gamma__conj_aab3cd27da81
