-- Prove2me | Theorems.hex_dc.hex_11.Thm_UpperTheory_V_Af_natCast_notMem_of_not_dvd
-- name    : UpperTheory.V.Af.natCast_notMem_of_not_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:18:29.569382+00:00
-- url     : https://prove2.me/theorems/dc11df99-3ade-5f5d-9ca9-d3e3e6e88444
-- title:
--   Af: nat Cast not Mem of not dvd
-- statement:
--   The Af construction uses the nat Cast not Mem of not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CountSys.lean#L83-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CountSys.lean#L83-L96

import Mathlib
import Definitions.hex_26.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsoOfFrob
import Definitions.hex_af.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CountSys
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Af
open NumberField IsDedekindDomain

theorem UpperTheory.V.Af.natCast_notMem_of_not_dvd {F : Type} [Field F] [NumberField F] {p M : ℕ} (hp : p.Prime)
    {w : HeightOneSpectrum (𝓞 F)} (hw : (p : 𝓞 F) ∈ w.asIdeal) (hM : ¬ p ∣ M) : (M : 𝓞 F) ∉ w.asIdeal := by sorry
