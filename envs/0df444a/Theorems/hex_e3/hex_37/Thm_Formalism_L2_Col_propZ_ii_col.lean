-- Prove2me | Theorems.hex_e3.hex_37.Thm_Formalism_L2_Col_propZ_ii_col
-- name    : Formalism.L2.Col.propZ_ii_col
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:00:35.186925+00:00
-- url     : https://prove2.me/theorems/e3375a3f-b767-542e-b584-d0f93cabba60
-- title:
--   Col: prop Z ii col
-- statement:
--   The Col construction uses the prop Z ii col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/SummandSlopeAtDecoratedLattice.lean#L228-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/SummandSlopeAtDecoratedLattice.lean#L228-L250

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality

theorem Formalism.L2.Col.propZ_ii_col : ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
    (Ch : Chars X Pr R.m) (hX : X.Ok) (u : Pr.Word) (a b' L eta S : ℝ),
    NumbersC Pr R u C₀ a b' L eta S → WtWin W u C₀ a b' S →
    (colGSD W Ch u 0).OrthMean (colOk W Ch hX u 0) → SummandSlopeAtDecoratedLattice W Ch u →
    (∀ τ, DualSlope X.K (W.lamTrue u 0 τ)) → (∀ τ, SlopeLeMax X.K (W.lamTrue u 0 τ)) →
    (∀ τ, MaxSlopeNablaBound X.K (kap_succ R) (W.lamTrue u 0 τ)) →
    ZiiC W u C a b' L S ≤ (Mu0H W Ch hX u).mu := by sorry
