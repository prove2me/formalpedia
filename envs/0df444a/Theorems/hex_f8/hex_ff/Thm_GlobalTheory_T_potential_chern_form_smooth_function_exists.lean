-- Prove2me | Theorems.hex_f8.hex_ff.Thm_GlobalTheory_T_potential_chern_form_smooth_function_exists
-- name    : GlobalTheory.T.potential_chern_form_smooth_function_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:20:03.958075+00:00
-- url     : https://prove2.me/theorems/f8ff3075-12bd-5068-85b8-1aca65814723
-- title:
--   T: potential chern form smooth function exists
-- statement:
--   The T construction uses the potential chern form smooth function exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialChernFormSmoothFunctionExistsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialChernFormSmoothFunctionExistsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_29.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChernFormSmoothFunctionExists
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_03.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChernFormSmoothFunctionExistsStatement
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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

theorem GlobalTheory.T.potential_chern_form_smooth_function_exists : Hypotheses2 → HypothesesH → ∀ (D : D7) (O : Setup D) (x : GlobalTheory.ShFam.ToroidalCompactificationData O.s) (P : PolOf x O.Φ), O.CoreWith x P → ∀ (A : SlopeTestRemainingChoices O.Y) (T : Real0 O.Y) (H : Ht O.Y) (R : O.Reads A T H) (c : O.s.Comp) (σ : Fin ((T.M c).n + 1)) (m : (GlobalTheory.TrueGeo.cxSt D.what₂.LL).Met (O.var c) ((R.man c).ε σ) (P.bd c)) (L : ReciprocityTheory.AnForm.M.LocPot ((T.M c).X σ)), IsPot ((R.man c).pt σ) m L → ReciprocityTheory.AnForm.M.IsPotential ((T.M c).A σ) L → ∃ g : (T.M c).X σ → ℝ, ((T.M c).A σ).Smooth g ∧ LeviEq ((T.M c).A σ) L ((T.F c).th A.dir σ + ((T.F c).a σ).rsmul (-1) + ReciprocityTheory.AnForm.M.LocPot.ofFun g) := by sorry
