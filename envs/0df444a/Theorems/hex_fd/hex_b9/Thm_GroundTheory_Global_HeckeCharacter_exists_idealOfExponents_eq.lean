-- Prove2me | Theorems.hex_fd.hex_b9.Thm_GroundTheory_Global_HeckeCharacter_exists_idealOfExponents_eq
-- name    : GroundTheory.Global.HeckeCharacter.exists_idealOfExponents_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:52:15.796139+00:00
-- url     : https://prove2.me/theorems/fdb9ad2a-292a-53a0-a9ea-8eb7c21f92f9
-- title:
--   Hecke Character: exists ideal Of Exponents eq
-- statement:
--   The Hecke Character construction uses the exists ideal Of Exponents eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFinite.lean#L363-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFinite.lean#L363-L376

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology Filter
  MeasureTheory WithZero
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.exists_idealOfExponents_eq {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∃ n : HeightOneSpectrum (𝓞 K) →₀ ℤ, (∀ v, 0 ≤ n v) ∧ idealOfExponents n = I := by sorry
