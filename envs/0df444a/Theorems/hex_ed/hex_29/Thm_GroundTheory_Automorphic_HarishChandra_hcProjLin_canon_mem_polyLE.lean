-- Prove2me | Theorems.hex_ed.hex_29.Thm_GroundTheory_Automorphic_HarishChandra_hcProjLin_canon_mem_polyLE
-- name    : GroundTheory.Automorphic.HarishChandra.hcProjLin_canon_mem_polyLE
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T04:05:43.747671+00:00
-- url     : https://prove2.me/theorems/ed297060-2148-4a43-bd69-b9daa674f408
-- title:
--   Harish Chandra: hc Proj Lin canon mem poly LE
-- statement:
--   The Harish Chandra construction uses the hc Proj Lin canon mem poly LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraCentre/LeadingTerm.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraCentre/LeadingTerm.lean#L28-L34

import Mathlib
import Definitions.hex_0f.hex_cd.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Projection
import Definitions.hex_ec.hex_fa.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Capelli
import Definitions.hex_16.hex_6d.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_LeadingTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
open MvPolynomial
variable {n : ℕ}

theorem GroundTheory.Automorphic.HarishChandra.hcProjLin_canon_mem_polyLE {d : ℕ} {m : Fin n × Fin n →₀ ℕ} (hm : m.degree ≤ d) :
    hcProjLin (canon m) ∈ polyLE n d := by sorry
