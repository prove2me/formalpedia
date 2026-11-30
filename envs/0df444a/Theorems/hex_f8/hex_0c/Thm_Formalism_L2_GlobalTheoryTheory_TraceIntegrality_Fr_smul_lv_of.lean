-- Prove2me | Theorems.hex_f8.hex_0c.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_smul_lv_of
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.smul_lv_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:38:43.305309+00:00
-- url     : https://prove2.me/theorems/f80c0c78-b8b6-4962-a42b-181d42b20319
-- title:
--   Fr: smul lv of
-- statement:
--   The Fr construction uses the smul lv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrLoc.lean#L102-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrLoc.lean#L102-L115

import Definitions.hex_7e.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrCore
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.Comp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
variable (v : HeightOneSpectrum (𝓞 F))

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.smul_lv_of {Λ Λ' : Submodule (𝓞 E) (n → E)} (t : E) (ht : ∀ x ∈ Λ, t • x ∈ Λ')
    {z : n → E ⊗[F] v.adicCompletion F} (hz : z ∈ lv v Λ) :
    inclE (F := F) (v.adicCompletion F) t • z ∈ lv v Λ' := by sorry
