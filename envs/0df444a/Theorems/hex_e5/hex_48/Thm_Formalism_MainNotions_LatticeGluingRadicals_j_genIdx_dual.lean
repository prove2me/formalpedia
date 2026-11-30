-- Prove2me | Theorems.hex_e5.hex_48.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_genIdx_dual
-- name    : Formalism.MainNotions.LatticeGluingRadicals.j_genIdx_dual
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:47:25.188057+00:00
-- url     : https://prove2.me/theorems/e5488bf2-2042-5d0b-a1b9-30f35bfff565
-- title:
--   Lattice Gluing Radicals: j gen Idx dual
-- statement:
--   The Lattice Gluing Radicals construction uses the j gen Idx dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L7103-L7112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L7103-L7112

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {e : ℕ}

theorem Formalism.MainNotions.LatticeGluingRadicals.j_genIdx_dual {u : Fin e → S.V} (hu : LinearIndependent E u) {M : Submodule (𝓞 E) S.V} (hM : M.FG)
    (h : spanE S M = Submodule.span E (Set.range u)) (hU : spanE S M ⊓ orth S (spanE S M) = ⊥) :
    j_Lat (M.comap (j_iotaO u)) ∧ j_Lat ((dualIn S M).comap (j_iotaO u)) ∧
    genIdx S (dualIn S M) M =
      (j_del (M.comap (j_iotaO u)) : ℝ) / (j_del ((dualIn S M).comap (j_iotaO u)) : ℝ) := by sorry
