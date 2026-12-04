-- Prove2me | Theorems.hex_f0.hex_d7.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_length_quotient_map_of_inverse
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.length_quotient_map_of_inverse
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:46:26.904709+00:00
-- url     : https://prove2.me/theorems/f0d7ab1a-f30e-54f4-ba5e-bb936d4f369e
-- title:
--   Local Lattice Bases: length quotient map of inverse
-- statement:
--   The Local Lattice Bases construction uses the length quotient map of inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LocalBasisChangeDecompCompatible.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LocalBasisChangeDecompCompatible.lean#L36-L38

import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_ec.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LinearIndependentProdRenameOfCard
import Definitions.hex_db.hex_37.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LocalBasisChangeDecompCompatible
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
open MvPolynomial

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.length_quotient_map_of_inverse {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M] (f g : M →ₗ[O] M)
    (h1 : ∀ x, f (g x) = x) (h2 : ∀ x, g (f x) = x) (A B : Submodule O M) :
    Module.length O (A.map f ⧸ (B.map f).comap (A.map f).subtype) = Module.length O (A ⧸ B.comap A.subtype) := by sorry
