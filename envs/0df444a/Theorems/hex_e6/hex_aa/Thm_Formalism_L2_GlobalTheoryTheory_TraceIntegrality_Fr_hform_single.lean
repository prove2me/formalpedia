-- Prove2me | Theorems.hex_e6.hex_aa.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_hform_single
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.hform_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:43.02681+00:00
-- url     : https://prove2.me/theorems/e6aa266c-99b4-58f8-9578-82748071d386
-- title:
--   Fr: hform single
-- statement:
--   The Fr construction uses the hform single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrSep.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrSep.lean#L74-L76

import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
import Definitions.hex_cf.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieSep
import Definitions.hex_f9.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieIdx
import Definitions.hex_f0.hex_62.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrSep
import Theorems.hex_28.hex_28.Thm_Formalism_UG_P_hform_single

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
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.Comp Formalism.L2.Herm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.hform_single {n : Type} [Fintype n] [DecidableEq n] (σ : E →+* E) (A : Matrix n n E) (i j : n) :
    hform σ A (Pi.single i 1) (Pi.single j 1) = A i j := by sorry
