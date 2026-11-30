-- Prove2me | Theorems.hex_f2.hex_0f.Thm_GlobalTheory_FrameDual_uniform
-- name    : GlobalTheory.FrameDual.uniform
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:08:09.527976+00:00
-- url     : https://prove2.me/theorems/f20f33b3-6347-5492-b63d-dfcd9c20c62a
-- title:
--   Frame Dual: uniform
-- statement:
--   The Frame Dual construction uses the uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeLocalBasisRealSubfield.lean#L104-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeLocalBasisRealSubfield.lean#L104-L155

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_53.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLocalBasisRealSubfield
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.SUCong
open GlobalTheory GlobalTheory.FrameDual
open ReciprocityTheory.ChartRestriction.G.FD

theorem GlobalTheory.FrameDual.uniform {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    {Λ : Submodule (𝓞 E) (Fin r → E)} (hFG : Λ.FG)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (Q : Matrix (Fin r) (Fin r) E)
    (h2 : ∀ x ∈ Λ, ∃ s : 𝓞 (maximalRealSubfield E), s ∉ v.asIdeal ∧
      algebraMap (maximalRealSubfield E) E s • Q *ᵥ x ∈ GlobalTheory.AdelicU.stdLattice E r) :
    ∃ s₀ : 𝓞 (maximalRealSubfield E), s₀ ∉ v.asIdeal ∧
      ∀ y ∈ Λ, ∀ k, IsIntegral ℤ (algebraMap (maximalRealSubfield E) E s₀ * (Q *ᵥ y) k) := by sorry
