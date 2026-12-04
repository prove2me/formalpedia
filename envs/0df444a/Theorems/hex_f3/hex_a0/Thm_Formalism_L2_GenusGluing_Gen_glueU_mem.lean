-- Prove2me | Theorems.hex_f3.hex_a0.Thm_Formalism_L2_GenusGluing_Gen_glueU_mem
-- name    : Formalism.L2.GenusGluing.Gen.glueU_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:14:39.292353+00:00
-- url     : https://prove2.me/theorems/f3a0e070-4354-50cb-b1f8-20a796f5187a
-- title:
--   Gen: glue U mem
-- statement:
--   The Gen construction uses the glue U mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/GlueSmulSame.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/GlueSmulSame.lean#L46-L52

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
variable {A : Type} [CommRing A] {m : Type} [Fintype m] [DecidableEq m]

theorem Formalism.L2.GenusGluing.Gen.glueU_mem (σ : A →+* A) {e : A} (he : e * e = e) (hσ : σ e = e) {g : GL m A}
    (hg : g ∈ Formalism.UG.UJ σ (1 : Matrix m m A)) : glueU he g ∈ Formalism.UG.UJ σ (1 : Matrix m m A) := by sorry
