import CyclotomicForms.Section9.Mid5_1
import CyclotomicForms.Section9.Mid5_4609
import CyclotomicForms.Section9.Mid5_9217

namespace CyclotomicForms.Section9
open MidTable

theorem clear5 : Clear 5 1 10000 :=
  (region5_1.join (region5_4609.join region5_9217))

end CyclotomicForms.Section9
