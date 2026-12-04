-- Prove2me | Theorems.hex_f4.hex_ab.Thm_P2M_Formalism_L2_Col_DetChrL_mem_localization_of_smul_mem___6d4fe1d3dad8
-- name    : P2M_Formalism_L2_Col_DetChrL_mem_localization_of_smul_mem___6d4fe1d3dad8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:27:52.3179+00:00
-- url     : https://prove2.me/theorems/f4abae16-c0b1-52fb-93c2-8fa17de036fb
-- title:
--   P2 M Formalism L2 Col Det Chr L mem localization of smul mem   6d4fe1d3dad8: P2 M Formalism L2 Col Det Chr L mem localization of smul mem   6d4fe1d3dad8
-- statement:
--   The P2 M Formalism L2 Col Det Chr L mem localization of smul mem   6d4fe1d3dad8 construction uses the P2 M Formalism L2 Col Det Chr L mem localization of smul mem   6d4fe1d3dad8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MemLocPOfSmul.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MemLocPOfSmul.lean#L22-L26

import Mathlib
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_c8.hex_c6.Def_Formalism_LocalToGlobal_Columns_MemLocPOfSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.DetChrL
open Formalism.BasicNotions Formalism.L2.DIV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}

theorem P2M_Formalism_L2_Col_DetChrL_mem_localization_of_smul_mem___6d4fe1d3dad8 (P : HeightOneSpectrum (𝓞 E)) (N : Submodule (𝓞 E) (Sp E n)) {s : 𝓞 E}
    (hs : s ∉ P.asIdeal) {w : Sp E n} (h : s • w ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal N) : w ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal N := by sorry

alias «Formalism».«L2».«Col».«DetChrL».«mem_localization_of_smul_mem'₂» := P2M_Formalism_L2_Col_DetChrL_mem_localization_of_smul_mem___6d4fe1d3dad8
