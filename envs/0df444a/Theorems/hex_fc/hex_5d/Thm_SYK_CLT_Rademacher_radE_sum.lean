-- Prove2me | Theorems.hex_fc.hex_5d.Thm_SYK_CLT_Rademacher_radE_sum
-- name    : SYK.CLT.Rademacher.radE_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:17.617716+00:00
-- url     : https://prove2.me/theorems/fc5d4dec-4ecb-5755-ac27-c4f870a79ceb
-- title:
--   Rademacher: rad E sum
-- statement:
--   The Rademacher construction uses the rad E sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/Rademacher.lean#L72-L75
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/Rademacher.lean#L72-L75

module
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Definitions.hex_b7.hex_39.Def_SYK_CLT_Chaos_Rademacher
set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SYK.GaussianChaos
open SYK SYK.CLT SYK.CLT.Rademacher

theorem SYK.CLT.Rademacher.radE_sum (N : ℕ) {ι : Type*} (s : Finset ι) (f : ι → (Fin N → Bool) → ℝ) :
    radE N (fun ε => ∑ i ∈ s, f i ε) = ∑ i ∈ s, radE N (f i) := by sorry
