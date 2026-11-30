-- Prove2me | Theorems.hex_ef.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_KerBC_inf_top_prod
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC.inf_top_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:06:35.106517+00:00
-- url     : https://prove2.me/theorems/efd1fbe5-9dab-5a53-86a4-6295ef7c4fd2
-- title:
--   Ker BC: inf top prod
-- statement:
--   The Ker BC construction uses the inf top prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CharacterLatticeBaseChangeFree.lean#L80-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CharacterLatticeBaseChangeFree.lean#L80-L100

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_ae.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeBaseChangeQuotientStatement
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SmulMemSpanOver
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_5a.hex_78.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterLatticeBaseChangeFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC
open GlobalTheory.CompanionTheory.Ar.Num
variable {o Ω C : Type} [CommRing o] [Field Ω] [Field C] [Algebra o Ω] [Algebra o C] [Algebra Ω C]
  [IsScalarTower o Ω C] (R : Subalgebra o Ω) (RC : Subalgebra o C)
  (hR : ∀ a ∈ R, algebraMap Ω C a ∈ RC)
  {V Vc : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup Vc] [Module C Vc] [Module Ω Vc]
  [IsScalarTower Ω C Vc]
  {Z Zc : Type} [AddCommGroup Z] [Module Ω Z] [AddCommGroup Zc] [Module C Zc] [Module Ω Zc]
  [IsScalarTower Ω C Zc]
  (b : V →ₗ[Ω] Vc) (b' : Z →ₗ[Ω] Zc)
include hR

theorem GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC.inf_top_prod (hb : IsBaseChange C b) (hb' : IsBaseChange C b')
    (Γ : AddSubgroup (V × Z)) (H : AddSubgroup Z) (N : ℕ) (hs : ∀ a ∈ R, ∀ v ∈ Γ, a • v ∈ Γ)
    (hf : LocFree R N (Γ.map (AddMonoidHom.snd V Z))) (hle : H ≤ Γ.map (AddMonoidHom.snd V Z))
    (hH : ∀ a ∈ R, ∀ v ∈ H, a • v ∈ H) :
    spanOver RC (Prod.map b b' '' Γ) ⊓ (⊤ : AddSubgroup Vc).prod (spanOver RC (b' '' H)) =
      spanOver RC (Prod.map b b' '' (Γ ⊓ (⊤ : AddSubgroup V).prod H : AddSubgroup (V × Z))) := by sorry
