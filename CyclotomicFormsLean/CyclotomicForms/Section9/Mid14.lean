import CyclotomicForms.Section9.Mid14_1
import CyclotomicForms.Section9.Mid14_4609
import CyclotomicForms.Section9.Mid14_9217
import CyclotomicForms.Section9.Mid14_13825
import CyclotomicForms.Section9.Mid14_18433
import CyclotomicForms.Section9.Mid14_23041
import CyclotomicForms.Section9.Mid14_27649
import CyclotomicForms.Section9.Mid14_32257
import CyclotomicForms.Section9.Mid14_36865

namespace CyclotomicForms.Section9
open MidTable

theorem clear14 : Clear 14 1 40000 :=
  (((region14_1.join region14_4609).join (region14_9217.join region14_13825)).join ((region14_18433.join region14_23041).join (region14_27649.join (region14_32257.join region14_36865))))

end CyclotomicForms.Section9
