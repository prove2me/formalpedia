-- Prove2me | Theorems.hex_fd.hex_66.Thm_GlobalTheory_LatTrace_aeval_mulVec_of_eigen
-- name    : GlobalTheory.LatTrace.aeval_mulVec_of_eigen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:43:27.368912+00:00
-- url     : https://prove2.me/theorems/fd66ae2c-923f-489e-8c31-3b870cdf5736
-- title:
--   Lat Trace: aeval mul Vec of eigen
-- statement:
--   The Lat Trace construction uses the aeval mul Vec of eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceIntegralOfPreservedLattice.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceIntegralOfPreservedLattice.lean#L12-L27

import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_5a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceIntegralOfPreservedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.LatTrace
open Polynomial

theorem GlobalTheory.LatTrace.aeval_mulVec_of_eigen {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : Type*}
    [Fintype n] [DecidableEq n]
    (Q : Matrix n n S) (μ : S) (v : n → S) (hv : Q *ᵥ v = μ • v) (p : R[X]) :
    (aeval Q p) *ᵥ v = (aeval μ p) • v := by sorry
