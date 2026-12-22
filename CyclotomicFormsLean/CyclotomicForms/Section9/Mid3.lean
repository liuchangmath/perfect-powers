import CyclotomicForms.Section9.Mid3_1
import CyclotomicForms.Section9.Mid3_4609
import CyclotomicForms.Section9.Mid3_9217

namespace CyclotomicForms.Section9
open MidTable

theorem clear3 : Clear 3 1 10000 :=
  (region3_1.join (region3_4609.join region3_9217))

end CyclotomicForms.Section9
