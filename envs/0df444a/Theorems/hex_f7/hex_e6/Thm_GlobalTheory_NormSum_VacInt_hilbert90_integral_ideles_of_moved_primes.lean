-- Prove2me | Theorems.hex_f7.hex_e6.Thm_GlobalTheory_NormSum_VacInt_hilbert90_integral_ideles_of_moved_primes
-- name    : GlobalTheory.NormSum.VacInt.hilbert90_integral_ideles_of_moved_primes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:04:02.095857+00:00
-- url     : https://prove2.me/theorems/f7e6e352-8f7c-5a74-9033-fa79c1611954
-- title:
--   Vac Int: hilbert90 integral ideles of moved primes
-- statement:
--   The Vac Int construction uses the hilbert90 integral ideles of moved primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Hilbert90IntegralIdelesOfMovedPrimes.lean#L302-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Hilbert90IntegralIdelesOfMovedPrimes.lean#L302-L342

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_01.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseOneAddPreservingAdelicCompletion
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.VacInt
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped Pointwise
local notation "𝔸" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {E : Type} [Field E] [NumberField E]
local notation "𝒜" => E ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ
local notation "𝒮" => tensInt (F := ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ) (intOE E) (intAd ℚ)

theorem GlobalTheory.NormSum.VacInt.hilbert90_integral_ideles_of_moved_primes (c : E ≃ₐ[ℚ] E) (hcc : c * c = 1) (P : ℕ → Prop)
    (h : ∀ q : ℕ, q.Prime → P q → ∀ I : Ideal (𝓞 E), I.IsPrime → (q : 𝓞 E) ∈ I → c • I ≠ I)
    {u : 𝒜} (hu : u ∈ 𝒮) (hn : u * sigR (c : E →ₐ[ℚ] E) 𝔸 u = 1) (hs : eps E P * (u - 1) = u - 1) :
    ∃ x : (𝒜)ˣ, (x : 𝒜) ∈ 𝒮 ∧ ((x⁻¹ : (𝒜)ˣ) : 𝒜) ∈ 𝒮 ∧ (x : 𝒜) = u * sigR (c : E →ₐ[ℚ] E) 𝔸 x ∧
      ∃ y ∈ 𝒮, (x : 𝒜) - 1 = eps E P * y := by sorry
