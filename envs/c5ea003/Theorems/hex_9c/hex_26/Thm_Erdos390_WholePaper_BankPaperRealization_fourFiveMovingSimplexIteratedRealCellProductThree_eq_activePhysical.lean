-- Prove2me | Theorems.hex_9c.hex_26.Thm_Erdos390_WholePaper_BankPaperRealization_fourFiveMovingSimplexIteratedRealCellProductThree_eq_activePhysical
-- name    : Erdos390.WholePaper.BankPaperRealization.fourFiveMovingSimplexIteratedRealCellProductThree_eq_activePhysical
-- status  : Proved
-- author  : @doctosil
-- created : 2026-09-17T15:53:59.121342+00:00
-- url     : https://prove2.me/theorems/9c262b26-752d-44a6-a97e-b375cf8549d2
-- title:
--   Three-dimensional adjacent-cell integration identity
-- statement:
--   Let $A,Y,y\in\mathbb N$ satisfy $2\le y\le A\le Y$, and let $u\in\mathbb R$. Write $d(x)$ for the log-log Lebesgue density and $K_3(x,z,w)$ for the source real moving-simplex kernel with parameters $A,y,u$. Then
--
--   $$\sum_{p,q,r=A+1}^{Y}\int_{p-1}^p\int_{q-1}^q\int_{r-1}^r d(x)d(z)d(w)K_3(x,z,w)\,dw\,dz\,dx=\int_A^Y\int_A^Y\int_A^Yd(x)d(z)d(w)K_3(x,z,w)\,dw\,dz\,dx.$$
--
--   The identity identifies the iterated cell-product model with the active physical integral.
-- source:
--   https://github.com/ShouqiaoW/erdos/blob/61325b10bbdc29f4fb5e0618b414b9f2189333ad/390/lean/Erdos390/WholePaper/BankPaperFourFiveMovingSimplexCellIdentification.lean#L2279-L2379

import Mathlib
import Definitions.hex_76.hex_96.Def_erdos390_source_bank_interface
import Definitions.hex_5d.hex_4e.Def_erdos390_dickman_step_function
import Theorems.hex_39.hex_e2.Thm_MediumPNT
import Definitions.hex_75.hex_e8.Def_erdos390_analytic_foundations_001
import Theorems.hex_b9.hex_e5.Thm_Erdos390_Full_DickmanBasic_kernel_product_bound
import Theorems.hex_ea.hex_3f.Thm_Erdos390_Full_DickmanBasic_rho_pos_on_zero_five
import Theorems.hex_ee.hex_53.Thm_Erdos390_Full_DickmanBasic_kernel_secondDerivative_first_bound
import Definitions.hex_49.hex_ae.Def_erdos390_analytic_foundations_009

theorem Erdos390.WholePaper.BankPaperRealization.fourFiveMovingSimplexIteratedRealCellProductThree_eq_activePhysical :
∀ {A Y y : Nat} {u : Real},
  LE.le.{0} (2 : Nat) y →
    LE.le.{0} y A →
      LE.le.{0} A Y →
        Eq.{1} (Erdos390.WholePaper.BankPaperRealization.fourFiveMovingSimplexIteratedRealCellProductThree A Y y u)
          (Erdos390.WholePaper.BankPaperRealization.fourFiveMovingSimplexActivePhysicalIntegralThree A Y y u) := by sorry
