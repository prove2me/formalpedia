-- Prove2me | Theorems.hex_f8.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_chart_cover_core
-- name    : GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.chart_cover_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:35:11.028383+00:00
-- url     : https://prove2.me/theorems/f84825e2-aa19-50a4-a528-eb3aba708b1e
-- title:
--   Mdl: chart cover core
-- statement:
--   The Mdl construction uses the chart cover core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncModelFromLocalPatches.lean#L43-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncModelFromLocalPatches.lean#L43-L88

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
import Definitions.hex_ce.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelFromLocalPatches
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.chart_cover_core {P : Type} (u : P → Ω → Prop) (hu0 : ∀ p h, u p h → h ≠ 0) (C B : Set P)
    (Pt Bd : Set (Subring Ω)) (x : Fin (N + 1) → Ω) (c : Fin (N + 1)) (e : ℕ)
    (bd : Ideal (MRing (fun _ : Unit => Fin (N + 1))))
    (h1 : ∀ p ∈ C, ∃ h ∈ chartQ x c, u p h ∧ ∃ (z : Fin e → invAdj (chartQ x c) h) (n : ℕ),
      IsSncPatch Pt Bd e (invAdj (chartQ x c) h) z n)
    (h2 : ∀ I : Ideal (chartQ x c), I.IsPrime → ∃ p ∈ C, ∀ s : chartQ x c, s ∉ I ↔ u p (s : Ω))
    (h3 : ∀ h, h ∈ chartQ x c → h ≠ 0 → ∀ q : Ideal (invAdj (chartQ x c) h), q.IsPrime →
      ∃ p ∈ C, (∀ s : invAdj (chartQ x c) h, s ∉ q ↔ u p (s : Ω)) ∧
        ∀ (z : Fin e → invAdj (chartQ x c) h) (n : ℕ), IsSncPatch Pt Bd e (invAdj (chartQ x c) h) z n →
          (p ∈ B ↔ ∃ i : Fin e, (i : ℕ) < n ∧ z i ∈ q))
    (h4 : ∀ p ∈ C, (p ∈ B ↔ ∀ g ∈ bd, ¬ u p (ratEval x c g))) :
    ∃ (m : ℕ) (f a : Fin m → Ω), (∀ l, f l ∈ chartQ x c) ∧ (∀ l, a l ∈ chartQ x c) ∧
      ∑ l, a l * f l = 1 ∧ ∀ l, f l ≠ 0 → ∀ S : Subalgebra ℚ Ω,
        S = Algebra.adjoin ℚ (insert (f l)⁻¹ (Set.range fun j => x j / x c)) →
        Algebra.Smooth ℚ S ∧ ∃ (z : Fin e → S) (n : ℕ), n ≤ e ∧
          LinearIndependent S (fun i => KaehlerDifferential.D ℚ S (z i)) ∧
          Submodule.span S (Set.range fun i => KaehlerDifferential.D ℚ S (z i)) = ⊤ ∧
          ∀ q : Ideal S, q.IsPrime →
            ((∀ g ∈ bd, ∀ s : S, (s : Ω) = ratEval x c g → s ∈ q) ↔
              ∃ i : Fin e, (i : ℕ) < n ∧ z i ∈ q) := by sorry
