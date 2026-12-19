-- Prove2me | Theorems.hex_e5.hex_03.Thm_GroundTheory_PAdicHodge_WAFrac_false_of_mul_eq_tTilde_pow
-- name    : GroundTheory.PAdicHodge.WAFrac.false_of_mul_eq_tTilde_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:10:36.000111+00:00
-- url     : https://prove2.me/theorems/e5033938-652c-57e3-9110-babdeb6b53b8
-- title:
--   WAFrac: false of mul eq t Tilde pow
-- statement:
--   The WAFrac construction uses the false of mul eq t Tilde pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracFinal.lean#L90-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracFinal.lean#L90-L115

import Mathlib
import Definitions.hex_d8.hex_c9.Def_GroundTheory_PAdicHodge_WAFracLemmaO
import Definitions.hex_f6.hex_6a.Def_GroundTheory_PAdicHodge_WAFracHelp
import Definitions.hex_1d.hex_75.Def_GroundTheory_PAdicHodge_WAFracAlg
import Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
import Definitions.hex_fe.hex_f4.Def_GroundTheory_PAdicHodge_WAFracFinal
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob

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
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
  {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable (ρ1 : Set.Ioo (0 : ℝ) 1) (hσ : (p : ℝ)⁻¹ ≤ ((inRad p ρ1 : Set.Ioc (0 : ℝ) ρ1) : ℝ))
  (h1 : (ρ1 : ℝ) ≤ radTwo p)
set_option maxHeartbeats 3200000
include hε hζ h1

theorem GroundTheory.PAdicHodge.WAFrac.false_of_mul_eq_tTilde_pow [FiniteDimensional ℚ_[p] K] {a b : BCrisPlus ℂ_[p] p} (hb : b ≠ 0)
    (hφ : phiPlus ℂ_[p] p a * b = (p : BCrisPlus ℂ_[p] p) * a * phiPlus ℂ_[p] p b)
    (hrel : ∀ σ : Gal(PadicAlgCl p/K), σ • a * b - a * σ • b =
      algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) (kummerC hε hζ σ : ℚ_[p]) * periodTPlus hε * σ • b * b)
    {m : ℕ} {Y : (𝓣).Ann ρ1 (inRad p ρ1)}
    (hY : Y * bcrisToAnn hσ b = (𝓣).toAnn ρ1 (inRad p ρ1) (tTildeExt p ε ρ1) ^ m * bcrisToAnn hσ a) :
    False := by sorry
