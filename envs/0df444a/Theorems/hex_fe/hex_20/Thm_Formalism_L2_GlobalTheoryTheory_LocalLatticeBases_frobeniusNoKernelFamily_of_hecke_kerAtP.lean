-- Prove2me | Theorems.hex_fe.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_frobeniusNoKernelFamily_of_hecke_kerAtP
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.frobeniusNoKernelFamily_of_hecke_kerAtP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:35:37.987285+00:00
-- url     : https://prove2.me/theorems/fe20a420-ecbf-5870-a9b6-37ef91cf041a
-- title:
--   Local Lattice Bases: frobenius No Kernel Family of hecke ker At P
-- statement:
--   The Local Lattice Bases construction uses the frobenius No Kernel Family of hecke ker At P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PDnDil.lean#L352-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PDnDil.lean#L352-L354

import Definitions.hex_d3.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfHeckeRamified
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_13.hex_98.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PDnDil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.frobeniusNoKernelFamily_of_hecke_kerAtP (h1 : HeckeRelationsFamily)
    (hL : ∀ (D : D7) (u : D.what₂.Word) (Tf : FormsTied D u), ChiFin Tf → LocalToGlobal₂ Tf ∧ DnDilLocW Tf) : FrobeniusNoKernelFamily := by sorry
