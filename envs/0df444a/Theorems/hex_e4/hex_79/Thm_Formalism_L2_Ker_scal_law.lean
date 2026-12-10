-- Prove2me | Theorems.hex_e4.hex_79.Thm_Formalism_L2_Ker_scal_law
-- name    : Formalism.L2.Ker.scal_law
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T17:42:12.312791+00:00
-- url     : https://prove2.me/theorems/e4791089-9311-5989-a28c-5f573fc2dc12
-- title:
--   Ker: scal law
-- statement:
--   The Ker construction uses the scal law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L106-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L106-L143

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {k K : Type} [CommRing k] [Field K]

theorem Formalism.L2.Ker.scal_law (ξ : kˣ →* Kˣ) {r n n' d d' : ℕ} (hn : n = r + d) (hn' : n' = r + d') (hr : r ≤ n) (hr' : r ≤ n')
    (A Ai : Matrix (Fin n) (Fin n) k) (B C : Matrix (Fin n') (Fin n') k)
    (hA : LLz r A) (hC : LLz r C) (h1 : Ai * A = 1) (h2 : B * C = 1) :
    xiZ ξ⁻¹ B.det * xiZ ξ Ai.det * (xiZ ξ (A.submatrix (Fin.castLE hr) (Fin.castLE hr)).det *
        xiZ ξ (B.submatrix (Fin.castLE hr') (Fin.castLE hr')).det) =
      (xiZ ξ (A.submatrix (brI hn) (brI hn)).det)⁻¹ * xiZ ξ (C.submatrix (brI hn') (brI hn')).det := by sorry
