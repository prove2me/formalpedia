-- Prove2me | Theorems.hex_e1.hex_3d.Thm_GlobalTheory_T_tendsto_mixed_integral_boundary
-- name    : GlobalTheory.T.tendsto_mixed_integral_boundary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:57:38.679004+00:00
-- url     : https://prove2.me/theorems/e13dc3ae-4da6-56fa-bef4-08b2c61233bc
-- title:
--   T: tendsto mixed integral boundary
-- statement:
--   The T construction uses the tendsto mixed integral boundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoMixedIntegralBoundaryStatement.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoMixedIntegralBoundaryStatement.lean#L8-L14

import Mathlib
import Definitions.hex_aa.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoMixedIntegralBoundary
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoMixedIntegralBoundaryStatement
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tendsto_mixed_integral_boundary : Hypotheses2 → HypothesesH → OnObj fun D O _ T _ _ => ∀ B : ℝ, 2 ≤ B → ∀ (τ : D.what₂.Tau) c (u : Wt O.Y),
    DomL O.Y.j u → ∀ g : (T.M c).Fun, (T.M c).Smooth g →
      (∀ σ x, x ∉ (T.M c).Z σ → g σ x = (T.F c).ph (fun σ' _ => if σ' = τ then (-1 : ℝ) else 0) σ x) →
      Filter.Tendsto (fun R => (T.M c).int (fun _ => (T.K B c).c1 (T.L B c u + (T.K B c).ar ((T.F c).phR R u)))
          ((T.F c).phR R (fun σ' _ => if σ' = τ then (-1 : ℝ) else 0)) -
        (T.M c).int (fun _ => (T.K B c).c1 (T.L B c u + (T.K B c).ar ((T.F c).phR R u))) g) Filter.atTop (nhds 0) := by sorry
