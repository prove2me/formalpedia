-- Prove2me | Theorems.hex_fb.hex_e7.Thm_GroundTheory_ProfCoh_valued_diagonal
-- name    : GroundTheory.ProfCoh.valued_diagonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:52:51.941251+00:00
-- url     : https://prove2.me/theorems/fbe7e1e6-9b8d-55c1-ba83-e3feb96185b8
-- title:
--   Prof Coh: valued diagonal
-- statement:
--   The Prof Coh construction uses the valued diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean#L30-L34

import Mathlib
import Definitions.hex_19.hex_c7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSUnram
import Definitions.hex_29.hex_cc.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSPresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup Function
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

theorem GroundTheory.ProfCoh.valued_diagonal (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    Valued.v ((finiteProj v (diagonal K x) : (v.adicCompletion K)ˣ) : v.adicCompletion K) =
      WithZero.exp (-ordAt v x) := by sorry
