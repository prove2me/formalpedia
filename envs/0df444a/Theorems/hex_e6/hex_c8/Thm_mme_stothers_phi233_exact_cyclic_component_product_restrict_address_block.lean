-- Prove2me | Theorems.hex_e6.hex_c8.Thm_mme_stothers_phi233_exact_cyclic_component_product_restrict_address_block
-- name    : mme_stothers_phi233_exact_cyclic_component_product_restrict_address_block
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-02T23:55:35.938905+00:00
-- url     : https://prove2.me/theorems/e6c8a49e-7f4f-4c79-b625-fee67a57c82a
-- title:
--   The exact $\Phi_{233}$ cyclic component product restricts to its literal address block
-- statement:
--   Fix an exact cyclic $\Phi_{233}$ edge, consisting of three addresses with the prescribed ten-entry joint profile. Let $P$ be the product containing each of the ten source-faithful component tensors with its prescribed multiplicity. Then the cyclic symmetrization of $P$ restricts to the literal graded address block attached to the edge:
--
--   $$
--   \operatorname{cyc}(P) \le_{\mathrm{res}} B_e.
--   $$
--
--   This identifies the common algebraic payload carried by every retained exact-profile edge. It combines the previously proved ten-component restriction atlas with the cyclic word-block factorization, and is the interface needed to convert retained-edge cardinality into weighted matrix-multiplication volume.
-- source:
--   A. M. Davie and A. J. Stothers, Improved Bound for Complexity of Matrix Multiplication (2013), the ten phi_233 factors and their cyclic product in Lemma 5.1(v), pp. 365--367; https://www.maths.ed.ac.uk/~sandy/a11164.pdf

import Definitions.hex_25.hex_93.Def_mme_stothers_phi233_cyclic_grading_address
import Definitions.hex_45.hex_c4.Def_mme_cyclicSymmetrization_public_perm
import Definitions.hex_8f.hex_c5.Def_mme_tensor_quotient
import Theorems.hex_b4.hex_15.Thm_mme_cyclic_grading_address_block_iso
import Theorems.hex_fa.hex_f5.Thm_mme_stothers_phi233_exact_component_product_restrict_outer_address_block

open MME

universe u

set_option autoImplicit false

theorem mme_stothers_phi233_exact_cyclic_component_product_restrict_address_block
    {K : Type u} [Field K] (q : ℕ)
    {N alpha beta gamma delta : ℕ}
    (e : MME.StothersFourth.Phi233.CyclicExactEdge
      N alpha beta gamma delta) :
    TensorObj.Restrict
      (cyclicSymmetrization
        (TensorObj.kronFin 10 (fun r ↦
          (MME.StothersFourth.Phi233.componentObj K q r).kronPow
            (MME.StothersFourth.Phi233.profileMultiplicity
              alpha beta gamma delta r))))
      (gradedAddressBlock
        (mmeCyclicTripleGrading
          (MME.StothersFourth.Phi233.outerGrading K q))
        (MME.StothersFourth.Phi233.cyclicGradingAddress
          (MME.StothersFourth.Phi233.exactToAmbient e))) := by
  sorry
