-- Prove2me | Theorems.hex_e4.hex_81.Thm_Formalism_L2_Pj_DatLin_li1
-- name    : Formalism.L2.Pj.DatLin.li1
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:42:23.874606+00:00
-- url     : https://prove2.me/theorems/e4810373-2b1a-4fec-a9a8-f8e3a2bd9295
-- title:
--   Dat Lin: li1
-- statement:
--   The Dat Lin construction uses the li1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DatTheta.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DatTheta.lean#L37-L40

import Mathlib
import Definitions.hex_99.hex_47.Def_Lemmata_FirstBlockLemmaH_Imports
import Definitions.hex_cd.hex_33.Def_Lemmata_GeneralBFactThirdVariant_Imports
import Definitions.hex_a2.hex_d3.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.DatLin
open NumberField TensorProduct
open scoped nonZeroDivisors ComplexConjugate
variable {E : Type} [Field E] [NumberField E]
variable (Ψ : Finset (E →+* ℂ))
variable {Ψ}

theorem Formalism.L2.Pj.DatLin.li1 (hΨ : ∀ σ : E →+* ℂ, σ ∈ Ψ ↔ ComplexEmbedding.conjugate σ ∉ Ψ)
    (x : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → ℝ)
    (hx : ∀ τ ∈ Ψ, ∑ k, (x k : ℂ) * τ ((RingOfIntegers.basis E k : 𝓞 E) : E) = 0) : x = 0 := by sorry
