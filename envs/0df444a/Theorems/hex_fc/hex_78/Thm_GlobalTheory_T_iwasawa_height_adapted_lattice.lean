-- Prove2me | Theorems.hex_fc.hex_78.Thm_GlobalTheory_T_iwasawa_height_adapted_lattice
-- name    : GlobalTheory.T.iwasawa_height_adapted_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T03:14:06.789535+00:00
-- url     : https://prove2.me/theorems/fc78f62f-7d3a-5d32-a0be-e94b7ebc2877
-- title:
--   T: iwasawa height adapted lattice
-- statement:
--   The T construction uses the iwasawa height adapted lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaHeightAdaptedLatticeStatement.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaHeightAdaptedLatticeStatement.lean#L11-L15

import Mathlib
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaHeightAdaptedLattice
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaHeightAdaptedLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.iwasawa_height_adapted_lattice : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E))
    (a : GL (Fin n) (AF F ⊗[F] E)), IsCMExt F E σ → Algebra.Unramified (𝓞 F) (𝓞 E) → IsHermND σ J →
      IsWittFrame σ J X Y → GlobalTheory.EisLine.IsAdapted σ J X Y L a → ∃ h : GAd σ J → ℝ, IsIwaHtG σ J (col0 X) L a h := by sorry
