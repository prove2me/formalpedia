-- Prove2me | solution 1 for OAI.MatrixMultiplication.AuxiliarySeparation.exists_normalized_nonneg_linear_of_no_nat_certificate_of_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-07T07:12:01.283005+00:00
-- url     : https://prove2.me/submissions/a0c997f0-5706-4b38-aabc-2c0ab1ca4eff

/-
Port of OpenAI math at adc7f1241b42e322a6451854ab7e4b4c146bf78a, with an all-fields extension and comparison to the MME tensor-rank model.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.


Copyright (c) 2026 harfe

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the "Software"), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.

-/

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.AddTorsor.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.MonotoneConvergence
import Theorems.hex_b0.hex_9a.Thm_OAI_MatrixMultiplication_AuxiliarySeparation_mem_rationalCone_of_nonneg_real_solution
import Definitions.hex_51.hex_35.Def_mme_omega

set_option autoImplicit false
set_option linter.all false
open scoped Classical

namespace OAI.MatrixMultiplication.AuxiliarySeparation
end OAI.MatrixMultiplication.AuxiliarySeparation
open OAI.MatrixMultiplication.AuxiliarySeparation

namespace OAIExtractedProof_9a13080ee208


set_option linter.all false

set_option autoImplicit false

section AllFieldsModule0/- BEGIN OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Convex.RationalDenominators -/
section AbstractModule2



namespace OAI

/-!
# Clearing denominators in nonnegative rational families
-/

namespace MatrixMultiplication.AuxiliarySeparation

/-- Every natural multiple of a denominator clears its nonnegative rational. -/
theorem exists_nat_eq_mul_rat_of_den_dvd {q : ℚ} (hq : 0 ≤ q)
    {D : ℕ} (hD : q.den ∣ D) :
    ∃ c : ℕ, (D : ℚ) * q = (c : ℚ) := by
  obtain ⟨k, rfl⟩ := hD
  refine ⟨k * q.num.toNat, ?_⟩
  have hnum : (q.num.toNat : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  push_cast
  rw [hnum]
  calc
    (q.den : ℚ) * k * q = k * ((q.den : ℚ) * q) := by ring
    _ = k * (q.num : ℚ) := by rw [Rat.den_mul_eq_num]

/-- A finite nonnegative rational family has a common positive denominator
which turns every coefficient into a natural number. -/
theorem exists_nat_mul_eq_nat {I : Type*} [Fintype I]
    (q : I → ℚ) (hq : ∀ i, 0 ≤ q i) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ, ∀ i, (D : ℚ) * q i = (c i : ℚ) := by
  classical
  let D : ℕ := ∏ i, (q i).den
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ (q i).den_pos
  have hc : ∀ i, ∃ c : ℕ, (D : ℚ) * q i = (c : ℚ) := by
    intro i
    exact exists_nat_eq_mul_rat_of_den_dvd (hq i)
      (Finset.dvd_prod_of_mem (fun j ↦ (q j).den) (Finset.mem_univ i))
  choose c hc using hc
  exact ⟨D, hD, c, hc⟩

end MatrixMultiplication.AuxiliarySeparation

end OAI

end AbstractModule2


/- BEGIN OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Convex.RationalCone -/
section AbstractModule3





namespace OAI

/-!+# Rational nonnegative certificates

Finite rational linear systems with a nonnegative real oai_arithmetic_solution have a
nonnegative rational oai_arithmetic_solution. Affinely independent convex representations
allow a rational-linear projection to preserve the coefficients exactly.
-/

namespace MatrixMultiplication.AuxiliarySeparation











/-- Nonnegative solvability of a finite rational linear system descends from
real coefficients to rational coefficients. The equation index type may be
infinite. -/
theorem exists_nonneg_rat_solution_of_real
    {I J : Type*} [Fintype I] (A : I → J → ℚ) (b : J → ℚ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ q : I → ℚ, (∀ i, 0 ≤ q i) ∧ ∀ j, ∑ i, q i * A i j = b j := by
  obtain ⟨x, hxpos, hxeq⟩ := h
  have hb := mem_rationalCone_of_nonneg_real_solution A b x hxpos hxeq
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ({x : ℚ // 0 ≤ x})).1 hb
  refine ⟨fun i ↦ (q i : ℚ), fun i ↦ (q i).property, ?_⟩
  intro j
  have hj := congrFun hq j
  simpa only [Finset.sum_apply, Pi.smul_apply, ← Nonneg.coe_smul, smul_eq_mul] using hj

/-- Clearing denominators turns a nonnegative real oai_arithmetic_solution of a rational
system into a positive integer multiple with natural coefficients. -/
theorem exists_nat_scaled_solution_of_nonneg_real
    {I J : Type*} [Fintype I] (A : I → J → ℚ) (b : J → ℚ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℚ) * A i j = (D : ℚ) * b j := by
  obtain ⟨q, hqpos, hqeq⟩ := exists_nonneg_rat_solution_of_real A b h
  obtain ⟨D, hDpos, c, hc⟩ := exists_nat_mul_eq_nat q hqpos
  refine ⟨D, hDpos, c, fun j ↦ ?_⟩
  calc
    ∑ i, (c i : ℚ) * A i j = ∑ i, ((D : ℚ) * q i) * A i j := by simp only [hc]
    _ = (D : ℚ) * ∑ i, q i * A i j := by rw [Finset.mul_sum]; simp only [mul_assoc]
    _ = (D : ℚ) * b j := by rw [hqeq]

/-- Integer form of finite cone certificate extraction. This is the form used
when the selected additive relations have integral coefficients. -/
theorem exists_nat_scaled_int_solution_of_nonneg_real
    {I J : Type*} [Fintype I] (A : I → J → ℤ) (b : J → ℤ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℤ) * A i j = (D : ℤ) * b j := by
  obtain ⟨x, hxpos, hxeq⟩ := h
  obtain ⟨D, hDpos, c, hc⟩ :=
    exists_nat_scaled_solution_of_nonneg_real
      (fun i j ↦ (A i j : ℚ)) (fun j ↦ (b j : ℚ))
      ⟨x, hxpos, by simpa using hxeq⟩
  refine ⟨D, hDpos, c, fun j ↦ ?_⟩
  exact_mod_cast hc j

end MatrixMultiplication.AuxiliarySeparation

end OAI

end AbstractModule3


/- BEGIN OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Convex.Farkas -/
section AbstractModule6



namespace OAI

/-!
# Finite rational cone duality

A finite family of integral vectors admits a normalized nonnegative linear
functional whenever the negative normalizing vector has no positive integral
multiple in the monoid generated by the family.
-/

namespace MatrixMultiplication.AuxiliarySeparation

/-- Closed-cone separation followed by rational certificate extraction yields
a normalized nonnegative linear functional. -/
theorem exists_normalized_nonneg_linear_of_no_nat_certificate_of_isClosed
    {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℤ) (u : J → ℤ)
    (hclosed : IsClosed (PointedCone.span ℝ
      (Set.range (fun i j ↦ (A i j : ℝ))) : Set (J → ℝ)))
    (hno : ¬ ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℤ) * A i j = -(D : ℤ) * u j) :
    ∃ L : (J → ℝ) →ₗ[ℝ] ℝ,
      L (fun j ↦ (u j : ℝ)) = 1 ∧
      ∀ i, 0 ≤ L (fun j ↦ (A i j : ℝ)) := by
  classical
  let C : ProperCone ℝ (J → ℝ) :=
    { toSubmodule := PointedCone.span ℝ (Set.range (fun i j ↦ (A i j : ℝ)))
      isClosed' := hclosed }
  have houtside : -(fun j ↦ (u j : ℝ)) ∉ C := by
    intro hmem
    obtain ⟨x, hx⟩ :=
      (Submodule.mem_span_range_iff_exists_fun ({x : ℝ // 0 ≤ x})).1 hmem
    have hreal : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
        ∀ j, ∑ i, x i * (A i j : ℝ) = ((-u j : ℤ) : ℝ) := by
      refine ⟨fun i ↦ (x i : ℝ), fun i ↦ (x i).property, fun j ↦ ?_⟩
      have hj := congrFun hx j
      simpa only [Finset.sum_apply, Pi.smul_apply, ← Nonneg.coe_smul,
        smul_eq_mul, Pi.neg_apply, Int.cast_neg] using hj
    obtain ⟨D, hD, c, hc⟩ :=
      exists_nat_scaled_int_solution_of_nonneg_real A (fun j ↦ -u j) hreal
    exact hno ⟨D, hD, c, fun j ↦ by simpa only [mul_neg, neg_mul] using hc j⟩
  obtain ⟨f, hf, hfu⟩ := C.hyperplane_separation_point houtside
  have hpos : 0 < f (fun j ↦ (u j : ℝ)) := by
    simpa only [map_neg, neg_neg, neg_lt_zero] using hfu
  refine ⟨(f (fun j ↦ (u j : ℝ)))⁻¹ • f.toLinearMap, ?_, fun i ↦ ?_⟩
  · simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
    exact inv_mul_cancel₀ hpos.ne'
  · change 0 ≤ (f (fun j ↦ (u j : ℝ)))⁻¹ * f (fun j ↦ (A i j : ℝ))
    exact mul_nonneg (inv_nonneg.mpr hpos.le)
      (hf _ (PointedCone.subset_span (Set.mem_range_self i)))



end MatrixMultiplication.AuxiliarySeparation

end OAI

end AbstractModule6


end AllFieldsModule0

end OAIExtractedProof_9a13080ee208

theorem solution.{u_1, u_2} :
    ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [Fintype J] (A : I → J → Int) (u : J → Int),
  @IsClosed (J → Real)
      (@Pi.topologicalSpace J (fun (a : J) => Real) fun (i : J) =>
        @UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real Real.pseudoMetricSpace))
      (@SetLike.coe
        (@PointedCone Real (J → Real) Real.semiring Real.partialOrder Real.instIsOrderedRing
          (@Pi.addCommMonoid J (fun (j : J) => Real) fun (i : J) => Real.instAddCommMonoid)
          (@Pi.Function.module J Real Real Real.semiring Real.instAddCommMonoid
            (@NormedSpace.toModule Real Real Real.normedField
              (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                  (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                    (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
              (@InnerProductSpace.toNormedSpace Real Real Real.instRCLike
                (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                  (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                    (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                      (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                (@RCLike.toInnerProductSpaceReal Real Real.instRCLike)))))
        (J → Real)
        (@Submodule.setLike
          (@Subtype Real fun (c : Real) =>
            @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real Real.partialOrder))
              (@OfNat.ofNat Real (nat_lit 0)
                (@Zero.toOfNat0 Real
                  (@MulZeroClass.toZero Real
                    (@NonUnitalNonAssocSemiring.toMulZeroClass Real
                      (@NonAssocSemiring.toNonUnitalNonAssocSemiring Real
                        (@Semiring.toNonAssocSemiring Real Real.semiring))))))
              c)
          (J → Real)
          (@Nonneg.semiring Real Real.semiring Real.partialOrder
            (@IsOrderedRing.toZeroLEOneClass Real Real.semiring Real.partialOrder Real.instIsOrderedRing)
            (@PointedCone._proof_1 Real Real.semiring Real.partialOrder Real.instIsOrderedRing)
            (@IsOrderedRing.toPosMulMono Real Real.semiring Real.partialOrder Real.instIsOrderedRing))
          (@Pi.addCommMonoid J (fun (j : J) => Real) fun (i : J) => Real.instAddCommMonoid)
          (@Nonneg.instModule Real (J → Real) Real.semiring Real.partialOrder Real.instIsOrderedRing
            (@Pi.addCommMonoid J (fun (j : J) => Real) fun (i : J) => Real.instAddCommMonoid)
            (@Pi.Function.module J Real Real Real.semiring Real.instAddCommMonoid
              (@NormedSpace.toModule Real Real Real.normedField
                (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                  (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                    (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                      (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                (@InnerProductSpace.toNormedSpace Real Real Real.instRCLike
                  (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                    (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                      (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                        (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                  (@RCLike.toInnerProductSpaceReal Real Real.instRCLike))))))
        (@PointedCone.span Real (J → Real) Real.semiring Real.partialOrder Real.instIsOrderedRing
          (@Pi.addCommMonoid J (fun (j : J) => Real) fun (i : J) => Real.instAddCommMonoid)
          (@Pi.Function.module J Real Real Real.semiring Real.instAddCommMonoid
            (@NormedSpace.toModule Real Real Real.normedField
              (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                  (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                    (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
              (@InnerProductSpace.toNormedSpace Real Real Real.instRCLike
                (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                  (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                    (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                      (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                (@RCLike.toInnerProductSpaceReal Real Real.instRCLike))))
          (@Set.range (J → Real) I fun (i : I) (j : J) => @Int.cast Real Real.instIntCast (A i j)))) →
    Not
        (∃ (D : Nat),
          And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D)
            (∃ (c : I → Nat),
              ∀ (j : J),
                @Eq Int
                  (∑ i : I,
                    @HMul.hMul Int Int Int (@instHMul Int Int.instMul) (@Nat.cast Int instNatCastInt (c i)) (A i j))
                  (@HMul.hMul Int Int Int (@instHMul Int Int.instMul)
                    (@Neg.neg Int Int.instNegInt (@Nat.cast Int instNatCastInt D)) (u j)))) →
      ∃ (L :
        @LinearMap Real Real Real.semiring Real.semiring
          (@RingHom.id Real (@Semiring.toNonAssocSemiring Real Real.semiring)) (J → Real) Real
          (@Pi.addCommMonoid J (fun (a : J) => Real) fun (i : J) => Real.instAddCommMonoid) Real.instAddCommMonoid
          (@Pi.Function.module J Real Real Real.semiring Real.instAddCommMonoid
            (@NormedSpace.toModule Real Real Real.normedField
              (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                  (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                    (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
              (@InnerProductSpace.toNormedSpace Real Real Real.instRCLike
                (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                  (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                    (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                      (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                (@RCLike.toInnerProductSpaceReal Real Real.instRCLike))))
          (@NormedSpace.toModule Real Real Real.normedField
            (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
              (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                  (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
            (@InnerProductSpace.toNormedSpace Real Real Real.instRCLike
              (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                  (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                    (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
              (@RCLike.toInnerProductSpaceReal Real Real.instRCLike)))),
        And
          (@Eq Real
            (@DFunLike.coe
              (@LinearMap Real Real Real.semiring Real.semiring
                (@RingHom.id Real (@Semiring.toNonAssocSemiring Real Real.semiring)) (J → Real) Real
                (@Pi.addCommMonoid J (fun (a : J) => Real) fun (i : J) => Real.instAddCommMonoid) Real.instAddCommMonoid
                (@Pi.Function.module J Real Real Real.semiring Real.instAddCommMonoid
                  (@NormedSpace.toModule Real Real Real.normedField
                    (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                          (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                    (@InnerProductSpace.toNormedSpace Real Real Real.instRCLike
                      (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                        (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                          (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                            (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                      (@RCLike.toInnerProductSpaceReal Real Real.instRCLike))))
                (@NormedSpace.toModule Real Real Real.normedField
                  (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                    (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                      (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                        (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                  (@InnerProductSpace.toNormedSpace Real Real Real.instRCLike
                    (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                          (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                    (@RCLike.toInnerProductSpaceReal Real Real.instRCLike))))
              (J → Real) (fun (x : J → Real) => Real)
              (@LinearMap.instFunLike Real Real (J → Real) Real Real.semiring Real.semiring
                (@Pi.addCommMonoid J (fun (a : J) => Real) fun (i : J) => Real.instAddCommMonoid) Real.instAddCommMonoid
                (@Pi.Function.module J Real Real Real.semiring Real.instAddCommMonoid
                  (@NormedSpace.toModule Real Real Real.normedField
                    (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                          (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                    (@InnerProductSpace.toNormedSpace Real Real Real.instRCLike
                      (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                        (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                          (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                            (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                      (@RCLike.toInnerProductSpaceReal Real Real.instRCLike))))
                (@NormedSpace.toModule Real Real Real.normedField
                  (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                    (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                      (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                        (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                  (@InnerProductSpace.toNormedSpace Real Real Real.instRCLike
                    (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                          (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                    (@RCLike.toInnerProductSpaceReal Real Real.instRCLike)))
                (@RingHom.id Real (@Semiring.toNonAssocSemiring Real Real.semiring)))
              L fun (j : J) => @Int.cast Real Real.instIntCast (u j))
            (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))
          (∀ (i : I),
            @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))
              (@DFunLike.coe
                (@LinearMap Real Real Real.semiring Real.semiring
                  (@RingHom.id Real (@Semiring.toNonAssocSemiring Real Real.semiring)) (J → Real) Real
                  (@Pi.addCommMonoid J (fun (a : J) => Real) fun (i : J) => Real.instAddCommMonoid)
                  Real.instAddCommMonoid
                  (@Pi.Function.module J Real Real Real.semiring Real.instAddCommMonoid
                    (@NormedSpace.toModule Real Real Real.normedField
                      (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                        (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                          (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                            (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                      (@InnerProductSpace.toNormedSpace Real Real Real.instRCLike
                        (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                          (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                            (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                              (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                        (@RCLike.toInnerProductSpaceReal Real Real.instRCLike))))
                  (@NormedSpace.toModule Real Real Real.normedField
                    (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                          (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                    (@InnerProductSpace.toNormedSpace Real Real Real.instRCLike
                      (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                        (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                          (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                            (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                      (@RCLike.toInnerProductSpaceReal Real Real.instRCLike))))
                (J → Real) (fun (x : J → Real) => Real)
                (@LinearMap.instFunLike Real Real (J → Real) Real Real.semiring Real.semiring
                  (@Pi.addCommMonoid J (fun (a : J) => Real) fun (i : J) => Real.instAddCommMonoid)
                  Real.instAddCommMonoid
                  (@Pi.Function.module J Real Real Real.semiring Real.instAddCommMonoid
                    (@NormedSpace.toModule Real Real Real.normedField
                      (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                        (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                          (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                            (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                      (@InnerProductSpace.toNormedSpace Real Real Real.instRCLike
                        (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                          (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                            (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                              (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                        (@RCLike.toInnerProductSpaceReal Real Real.instRCLike))))
                  (@NormedSpace.toModule Real Real Real.normedField
                    (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                          (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                    (@InnerProductSpace.toNormedSpace Real Real Real.instRCLike
                      (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Real
                        (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real
                          (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real
                            (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))
                      (@RCLike.toInnerProductSpaceReal Real Real.instRCLike)))
                  (@RingHom.id Real (@Semiring.toNonAssocSemiring Real Real.semiring)))
                L fun (j : J) => @Int.cast Real Real.instIntCast (A i j)))
:= @OAIExtractedProof_9a13080ee208.OAI.MatrixMultiplication.AuxiliarySeparation.exists_normalized_nonneg_linear_of_no_nat_certificate_of_isClosed
