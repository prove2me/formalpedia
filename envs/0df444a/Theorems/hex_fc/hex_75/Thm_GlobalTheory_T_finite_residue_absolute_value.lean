-- Prove2me | Theorems.hex_fc.hex_75.Thm_GlobalTheory_T_finite_residue_absolute_value
-- name    : GlobalTheory.T.finite_residue_absolute_value
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T14:56:08.635324+00:00
-- url     : https://prove2.me/theorems/fc75f058-b5b4-5f9f-abe3-fa7310589a54
-- title:
--   T: finite residue absolute value
-- statement:
--   The T construction uses the finite residue absolute value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteResidueAbsoluteValueStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteResidueAbsoluteValueStatement.lean#L12-L13

import Mathlib
import Definitions.hex_f8.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteResidueAbsoluteValue
import Mathlib
import Definitions.hex_28.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFrameVec
import Definitions.hex_c1.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteResidueAbsoluteValueStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open AlgebraicGeometry CategoryTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_residue_absolute_value : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (l : Level H) (c : Coeff l) (p : ℕ) [Fact p.Prime] (la : HeightOneSpectrum (𝓞 c.F)) (T : CDVR) (e : ℕ), 0 < e → 0 < ramOverZ la → (∀ x y : T.Fr, FinRd.absT p la T e (x * y) = FinRd.absT p la T e x * FinRd.absT p la T e y) ∧ FinRd.absT p la T e 1 = 1 ∧ (∀ x : T.Fr, x ≠ 0 → 0 < FinRd.absT p la T e x) ∧ ∀ x : T.Fr, FinRd.absT p la T e x ≤ 1 ↔ x ∈ (algebraMap T.V T.Fr).range := by sorry
