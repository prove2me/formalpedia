-- Prove2me | Theorems.hex_f9.hex_dd.Thm_GroundTheory_PAdicHodge_WAFrac_exists_fProd_gal
-- name    : GroundTheory.PAdicHodge.WAFrac.exists_fProd_gal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:03:59.647593+00:00
-- url     : https://prove2.me/theorems/f9ddc8e6-787f-5fb5-af61-69138bdc8171
-- title:
--   WAFrac: exists f Prod gal
-- statement:
--   The WAFrac construction uses the exists f Prod gal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L348-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L348-L375

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace WAEval WAPeriodT WABridge Filter
  Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem GroundTheory.PAdicHodge.WAFrac.exists_fProd_gal (σ : Gal(PadicAlgCl p/K)) (P0 : (𝓣).Pt) (ρ0 : Set.Ioo (0 : ℝ) 1)
    (h : ∃ u : (𝓣).int, IsUnit u ∧ ((galIso σ).ψ P0.1 : WC p) = u * P0.1) :
    ∃ v v' : (𝓣).RobbaExt ρ0,
      (galIso σ).extMap ρ0 (fInf P0 ρ0).prod = (fInf P0 ρ0).prod * v ∧ v * v' = 1 := by sorry
