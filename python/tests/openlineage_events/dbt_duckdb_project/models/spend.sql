select customer, sum(amount) as total from {{ ref('big_orders') }} group by customer
