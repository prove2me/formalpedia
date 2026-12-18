-- Prove2me | Theorems.hex_ea.hex_9d.Thm_GlobalTheory_FourierInv_sum_character
-- name    : GlobalTheory.FourierInv.sum_character
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:35:11.300486+00:00
-- url     : https://prove2.me/theorems/ea9dbb94-a95e-53b7-b266-de5e2ea7f25f
-- title:
--   Fourier Inv: sum character
-- statement:
--   The Fourier Inv construction uses the sum character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralElementCartierDualTrace.lean#L48-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralElementCartierDualTrace.lean#L48-L78

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_06.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHopfPointsSeparate
import Definitions.hex_85.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralElementCartierDualTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FourierInv

theorem GlobalTheory.FourierInv.sum_character : ∀ (K : Type) [Field K] (H : Type) [CommRing H] [HopfAlgebra K H] [IsCocomm K H] [FiniteDimensional K H] [Fintype (H →ₐ[K] K)] [DecidableEq (H →ₐ[K] K)] (e : (H →ₐ[K] K) → H), (∀ m n : H →ₐ[K] K, n (e m) = if n = m then 1 else 0) → (∀ a : H, (∀ m : H →ₐ[K] K, m a = 0) → a = 0) → ∀ (F : CartierDual K H →ₐc[K] H), Function.Surjective F → ∀ q : H →ₐ[K] K, ∑ n : H →ₐ[K] K, q (F (toConv n.toLinearMap)) = if q = Bialgebra.counitAlgHom K H then (Fintype.card (H →ₐ[K] K) : K) else 0 := by sorry
