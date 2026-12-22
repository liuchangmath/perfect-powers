import CyclotomicForms.Section9.Mid15_1
import CyclotomicForms.Section9.Mid15_4609
import CyclotomicForms.Section9.Mid15_9217
import CyclotomicForms.Section9.Mid15_13825

namespace CyclotomicForms.Section9
open MidTable

theorem clear15 : Clear 15 1 17000 :=
  ((region15_1.join region15_4609).join (region15_9217.join region15_13825))

end CyclotomicForms.Section9
