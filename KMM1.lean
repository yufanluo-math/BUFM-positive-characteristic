import CoreBatch19329
import CoreBatch19239




/-!
# Matrix independence on the cuspidal spectrum

The equal and unequal rank estimates are obtained by the two adelic
unfoldings in KMTransport and KMDuo. Combining their Mellin consequences
with global multiplicity one supplies the original rank-independent input.
-/

set_option autoImplicit false
set_option Elab.async false
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms

universe u

namespace Journal.PrimeEval

theorem geometric_estimates : GeometricEstimates.{u} where
  same X Y _ _ hg S hS hx hy := Terminal.equal_packet X Y hg S hS hx hy
  lower X Y hm hx hy _ _ S hS hz hw :=
    (Terminal.Cross.lower_packet Y X hm hy hx S hS hw hz).swap

end Journal.PrimeEval

theorem matrix_closed : MatrixIndependence.{u} := Journal.PrimeEval.geometric_estimates.matrix



#check matrix_closed

end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms
