-- Prove2me | Theorems.hex_ff.hex_47.Thm_UpperTheory_N_h0_le
-- name    : UpperTheory.N.h0_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:25:15.173077+00:00
-- url     : https://prove2.me/theorems/ff47c5ab-4f65-5677-b798-c2f06bee16d5
-- title:
--   N: h0 le
-- statement:
--   The N construction uses the h0 le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/LenUnitInvariantsLe.lean#L55-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/LenUnitInvariantsLe.lean#L55-L71

import Mathlib
import Definitions.hex_d5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxLengthLocalInvariantsTwistedFractionModIntege
import Definitions.hex_0a.hex_b4.Def_Development_AutomorphicArithmetic_ResidueCharacters_LenUnitInvariantsLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open IsDiscreteValuationRing GlobalTheory.InvariantsKO
open UpperTheory UpperTheory.N

theorem UpperTheory.N.h0_le (D : D7) (i : D.nd.Loc) (col : Finset (HeightOneSpectrum (𝓞 D.host.E))) (hl2 : D.nd.l i = 2 → 2 ≤ D.nd.s0 i)
    (hs : 1 ≤ D.nd.s0 i) (hcol : ∀ u ∈ col, u ∈ placesOver D.host.E (D.nd.l i)) :
    ((h0 D.nd i col : ℚ) : ℝ) ≤ ((D.nd.s0 i + Nat.log (D.nd.l i) D.R.t : ℕ) : ℝ) := by sorry
