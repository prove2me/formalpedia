-- Prove2me | Theorems.hex_df.hex_73.Thm_GroundTheory_PAdicHodge_TeichLift_coeffB_sub_monoB
-- name    : GroundTheory.PAdicHodge.TeichLift.coeffB_sub_monoB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:07:47.942078+00:00
-- url     : https://prove2.me/theorems/df73ad82-2fb8-54f3-91aa-ab24edfd67ec
-- title:
--   Teich Lift: coeff B sub mono B
-- statement:
--   The Teich Lift construction uses the coeff B sub mono B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L185-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L185-L241

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}

theorem GroundTheory.PAdicHodge.TeichLift.coeffB_sub_monoB (b : T.B) (i : ℤ) (hi : T.coeffB b i ≠ 0) :
    T.coeffB (b - T.monoB i (T.coeffB b i)) = Function.update (T.coeffB b) i 0 := by sorry
