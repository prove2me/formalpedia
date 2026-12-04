-- Prove2me | Theorems.hex_dd.hex_4e.Thm_Formalism_L2_Ker_xp_mem_congN
-- name    : Formalism.L2.Ker.xp_mem_congN
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:18:44.993195+00:00
-- url     : https://prove2.me/theorems/dd4e1551-34b4-581e-95f0-c87dd5b0903b
-- title:
--   Ker: xp mem cong N
-- statement:
--   The Ker construction uses the xp mem cong N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/XiProd.lean#L77-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/XiProd.lean#L77-L99

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_08.hex_dd.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapENe
import Definitions.hex_40.hex_51.Def_Formalism_LocalToGlobal_Divisibility_TuplesLemmas
import Definitions.hex_60.hex_57.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_XiProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.DIV Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.L2.Ker.xp_mem_congN (N k : ℕ) (a : Eˣ) (b b' : 𝓞 E) (hb : ((k : ℕ) : E) * ((a : E) - 1) = (b : E))
    (hb' : ((k : ℕ) : E) * (((a⁻¹ : Eˣ) : E) - 1) = (b' : E)) (g : FiniteAdeleRing (𝓞 F) F) (hg : g ∈ intAd F)
    (d : FiniteAdeleRing (𝓞 F) F) (hd : d = ((N * k : ℕ) : FiniteAdeleRing (𝓞 F) F) * g) (hdd : d * d = d)
    (u : (AfE F E)ˣ) (hu : (u : AfE F E) = xpJ d (a : E)) : u ∈ congN F E N := by sorry
