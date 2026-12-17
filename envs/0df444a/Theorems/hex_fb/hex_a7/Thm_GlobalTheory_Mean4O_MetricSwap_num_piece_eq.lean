-- Prove2me | Theorems.hex_fb.hex_a7.Thm_GlobalTheory_Mean4O_MetricSwap_num_piece_eq
-- name    : GlobalTheory.Mean4O.MetricSwap.num_piece_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:32:39.134877+00:00
-- url     : https://prove2.me/theorems/fba7c279-b1c3-58d4-8506-7b5a66494fa3
-- title:
--   Metric Swap: num piece eq
-- statement:
--   The Metric Swap construction uses the num piece eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FRSubEqTopSub.lean#L21-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FRSubEqTopSub.lean#L21-L35

import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_15.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FRSubEqTopSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.MetricSwap
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M

theorem GlobalTheory.Mean4O.MetricSwap.num_piece_eq {e : ℕ} {M : Man e} (K K' : Calc M) (v : K.V) (v' : K'.V) (g : M.Fun) (hg : M.Smooth g)
    (hv : ∀ σ, LeviEq (M.A σ) (K.c1 v σ) (K'.c1 v' σ)) (S : Finset (Fin (e + 1))) (i : Fin (e + 1)) (hi : i ∈ S) :
    K.num (S.piecewise (fun _ => K.ar g) (fun _ => v)) = K'.num (S.piecewise (fun _ => K'.ar g) (fun _ => v')) := by sorry
