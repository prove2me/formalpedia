-- Prove2me | Theorems.hex_dc.hex_b5.Thm_Formalism_L2_DIV_mem_parLev
-- name    : Formalism.L2.DIV.mem_parLev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:08:13.356459+00:00
-- url     : https://prove2.me/theorems/dcb5d4cc-cf1e-5093-b133-dc707addd2bf
-- title:
--   DIV: mem par Lev
-- statement:
--   The DIV construction uses the mem par Lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DefGroup.lean#L749-L756
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DefGroup.lean#L749-L756

import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_7e.hex_41.Def_Formalism_SatakeDualWeyl_DefsCS
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
  {LL : Type} [CommRing LL]
variable {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {β : GL (Fin n) (E ⊗[F] Af F)} {D : LevDat E LL n}

theorem Formalism.L2.DIV.mem_parLev {x : GL (Fin n) (E ⊗[F] Af F)} :
    x ∈ parLev hc J β D ↔ x ∈ UA hc J ∧ x ∈ St β ∧ (∀ PP ∈ D.Pg, redFn β PP x ∈ blockTri (blkOf D.r D.t)) ∧
      ∀ PP ∈ D.Q, redFn β PP x ∈ blockTri (blk2 D.r) := by sorry
