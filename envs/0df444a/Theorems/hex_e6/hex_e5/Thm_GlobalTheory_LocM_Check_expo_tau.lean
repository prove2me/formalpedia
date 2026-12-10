-- Prove2me | Theorems.hex_e6.hex_e5.Thm_GlobalTheory_LocM_Check_expo_tau
-- name    : GlobalTheory.LocM.Check.expo_tau
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T05:15:30.697053+00:00
-- url     : https://prove2.me/theorems/e6e5f203-790a-5333-a61e-b4d28cd2118b
-- title:
--   Check: expo tau
-- statement:
--   The Check construction uses the expo tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/HomShInvOfGIso.lean#L77-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/HomShInvOfGIso.lean#L77-L85

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperToroidalModelStructureMap
import Definitions.hex_ed.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HomShInvOfGIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.BoundaryLocalData GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Check
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}

theorem GlobalTheory.LocM.Check.expo_tau (ct : At S κ p) (l : PsiT D → ℕ → ℤ) (t : D.what₂.Tau) (i : Fin (S.Dw.mult (DV.tauEmb D t))) :
    ct.expo l (DV.tauEmb D t) i = l (D.eTau t) ((i : ℕ) + 1) := by sorry
