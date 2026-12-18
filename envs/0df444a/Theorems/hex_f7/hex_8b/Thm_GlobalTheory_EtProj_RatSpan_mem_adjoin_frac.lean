-- Prove2me | Theorems.hex_f7.hex_8b.Thm_GlobalTheory_EtProj_RatSpan_mem_adjoin_frac
-- name    : GlobalTheory.EtProj.RatSpan.mem_adjoin_frac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:24:45.673714+00:00
-- url     : https://prove2.me/theorems/f78b037b-39bc-5ab3-8774-8f581e893273
-- title:
--   Rat Span: mem adjoin frac
-- statement:
--   The Rat Span construction uses the mem adjoin frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlgebraMapBasicOpen.lean#L154-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlgebraMapBasicOpen.lean#L154-L162

import Mathlib
import Definitions.hex_33.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FRatioSelf
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_5b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraMapBasicOpen
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_65.hex_a1.Thm_GlobalTheory_AmpleLocal_frac
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechDR GlobalTheory.PD
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.EtProj GlobalTheory.EtProj.RatSpan
open GlobalTheory.ProjSpace GlobalTheory.ProjFrac
variable {N : ℕ}

theorem GlobalTheory.EtProj.RatSpan.mem_adjoin_frac {g : MvPolynomial (Fin (N + 1)) ℂ} (hg : g ∈ grading ℂ N 1)
    (s : Γ(PSpace ℂ N, Proj.basicOpen (grading ℂ N) g)) :
    s ∈ Algebra.adjoin ℂ (Set.range fun l => frac (grading ℂ N) (Proj.basicOpen (grading ℂ N) g)
      (MvPolynomial.X l) g (X_mem ℂ N l) hg le_rfl) := by sorry
