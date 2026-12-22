import CyclotomicForms.Section9.Mid7_1
import CyclotomicForms.Section9.Mid7_4609
import CyclotomicForms.Section9.Mid7_9217

namespace CyclotomicForms.Section9
open MidTable

theorem clear7 : Clear 7 1 10000 :=
  (region7_1.join (region7_4609.join region7_9217))

end CyclotomicForms.Section9
