-- Prove2me | Theorems.hex_e8.hex_4b.Thm_Formalism_MainNotions_LatticeGluingRadicals_i_glue3
-- name    : Formalism.MainNotions.LatticeGluingRadicals.i_glue3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:47:18.846468+00:00
-- url     : https://prove2.me/theorems/e84b20ac-db5b-5f06-8eda-c15eb042e291
-- title:
--   Lattice Gluing Radicals: i glue3
-- statement:
--   The Lattice Gluing Radicals construction uses the i glue3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L5063-L5068
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L5063-L5068

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ)
  (hu : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) {U U' : Submodule E S.V} (hc : IsCompl U U')
  (ho : ∀ x ∈ U, ∀ y ∈ U', S.hT x y = 0)
include hΛ hu hc ho

theorem Formalism.MainNotions.LatticeGluingRadicals.i_glue3 : Nonempty
    ((dualIn S (Λ ⊓ toO S U) ⧸ (Λ ⊓ toO S U).comap (dualIn S (Λ ⊓ toO S U)).subtype) ≃ₗ[𝓞 E]
      (dualIn S (Λ ⊓ toO S U') ⧸ (Λ ⊓ toO S U').comap (dualIn S (Λ ⊓ toO S U')).subtype)) := by sorry
